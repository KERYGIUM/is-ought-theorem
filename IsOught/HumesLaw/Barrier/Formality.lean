/-
Copyright (c) 2026. Released under the MIT license.
-/
import HumesLaw.Barrier.SDLInstance

/-!
# Formality: what it costs to narrow the situations

C1 says that an argument is valid when no *logically* possible situation makes its premises true
and its conclusion false. An alternative to C1 restricts the situations, for instance to the
ones where some bridge principle "if these facts hold, that ought holds" is true. In the abstract
core, narrowing is the same as adding a premise (`HumesLaw.Barrier.restrict_valid_iff`), and the
added premise is not purely factual whenever it lets an "ought" do work
(`HumesLaw.Barrier.narrowing_not_factual`). This file measures a further cost, in Standard
Deontic Logic.

A standard mark of *logical* consequence is **formality**: consequence is closed under uniform
substitution of formulas for atoms. SDL consequence is formal (`entails_subst`), and so is
consequence over any class of pointed models defined by a condition on frames
(`substClosed_of_frameClass`).

* `formal_sound_for_collapse`: over any nonempty class of situations whose consequence is formal,
  every valid argument stays valid when "it ought to be that φ" is read as "φ". (This is a
  semantic form of Makinson's theorem for logics containing D.)
* `formal_ought_entailed`, `no_formal_bridge`: a formal consequence relation derives "it ought to
  be that ψ" from ought-free premises only when ψ itself already follows from them by SDL alone.
  In particular it never derives `O p` from `q` for distinct atoms.
* `formal_ought_collapse`: if a formal consequence relation over a nonempty class derives
  `O ψ` from satisfiable ought-free premises, with ψ ought-free and not a logical truth, then it
  validates `φ → O φ` for *every* φ: "whatever is the case ought to be".
* `collapse_ought_iff`, `collapse_nothing_works`: that principle makes `O φ ↔ φ` true at every
  situation of the class, so no "ought" does real work anywhere in it.
* `formality_dilemma`: a narrowing that yields an ought from an is either is not formal, or
  validates "whatever is the case ought to be", and then nothing does real work in it.
* `formal_negative_ought_collapse`, `formality_dilemma_negative`: the same for negative oughts
  `¬ O ψ` (the form of "ought implies can" arguments): a formal narrowing that yields one
  validates `O φ → φ`, "whatever ought to be is the case".

`HumesLaw.Barrier.FormalityGeneral` proves the corresponding trilemma for every possible-situations
reading of "ought" (neighbourhood semantics), of which SDL is a special case; seriality is what
removes its middle horn here.

Both horns are inhabited. `bridgeNarrowing` builds the bridge `q → O p` into the situations and is
not formal (`bridgeNarrowing_not_formal`). `identityFrames` (each world its own only ideal
alternative) is formal and yields `p ⊨ O p` (`identityFrames_bridge`), at the price of
`φ → O φ` (`identityFrames_collapse`). `reflexiveFrames` does the same for negative oughts.
-/

namespace HumesLaw

variable {Atom : Type}

/-! ## Uniform substitution -/

/-- **Uniform substitution**: replace every atom `a` by the formula `σ a`. -/
def Formula.subst (σ : Atom → Formula Atom) : Formula Atom → Formula Atom
  | .atom a    => σ a
  | .bot       => .bot
  | .neg φ     => .neg (φ.subst σ)
  | .and φ ψ   => .and (φ.subst σ) (ψ.subst σ)
  | .or φ ψ    => .or (φ.subst σ) (ψ.subst σ)
  | .imp φ ψ   => .imp (φ.subst σ) (ψ.subst σ)
  | .ought φ   => .ought (φ.subst σ)

/-- The model `M` with every atom `a` re-valued as the truth value of `σ a`. The worlds and the
ideality relation are unchanged. -/
def Model.substModel (M : Model Atom) (σ : Atom → Formula Atom) : Model Atom :=
  { M with val := fun w a => sat M w (σ a) }

/-- **Substitution lemma.** A substitution instance is true at a world iff the original formula
is true there after re-valuing the atoms. -/
theorem sat_subst (M : Model Atom) (σ : Atom → Formula Atom) (φ : Formula Atom) (w : M.W) :
    sat M w (φ.subst σ) ↔ sat (M.substModel σ) w φ := by
  induction φ generalizing w with
  | atom _ => exact Iff.rfl
  | bot => exact Iff.rfl
  | neg φ ih => exact not_congr (ih w)
  | and φ ψ ihφ ihψ => exact and_congr (ihφ w) (ihψ w)
  | or φ ψ ihφ ihψ => exact or_congr (ihφ w) (ihψ w)
  | imp φ ψ ihφ ihψ => exact imp_congr (ihφ w) (ihψ w)
  | ought φ ih =>
    exact ⟨fun h v hv => (ih v).mp (h v hv), fun h v hv => (ih v).mpr (h v hv)⟩

/-- **SDL consequence is formal**: it is closed under uniform substitution. -/
theorem entails_subst {Γ : Theory (Formula Atom)} {φ : Formula Atom} (σ : Atom → Formula Atom)
    (h : Γ ⊨ φ) : Γ.image (Formula.subst σ) ⊨ φ.subst σ := by
  intro M w hΓ
  refine (sat_subst M σ φ w).mpr (h (M.substModel σ) w fun γ hγ => ?_)
  exact (sat_subst M σ γ w).mp (hΓ _ ⟨γ, hγ, rfl⟩)

end HumesLaw

namespace HumesLaw.Barrier.Formality

open HumesLaw HumesLaw.Barrier HumesLaw.Barrier.SDLInstance

variable {Atom : Type}

/-! ## Consequence over a narrowed class of situations -/

/-- Consequence over the pointed models in `B` only. `B` is any claim about SDL's situations,
that is, any narrowing of them. -/
def EntailsOn (B : Claim (narrow Atom)) (Γ : Theory (Formula Atom)) (φ : Formula Atom) : Prop :=
  ∀ (M : Model Atom) (w : M.W), B ⟨M, w⟩ → (∀ γ ∈ Γ, sat M w γ) → sat M w φ

/-- Consequence over `B` is validity over the situations where `B` holds, in the sense of the
abstract core (`HumesLaw.Barrier.ValidOn`). -/
theorem entailsOn_iff_validOn {B : Claim (narrow Atom)} {Γ : Theory (Formula Atom)}
    {φ : Formula Atom} : EntailsOn B Γ φ ↔ ValidOn B (premises Γ) (claim φ) := by
  constructor
  · intro h s hB hs
    exact h s.1 s.2 hB (forall_premises.mp hs)
  · intro h M w hB hs
    exact h ⟨M, w⟩ hB (forall_premises.mpr hs)

/-- Without narrowing, consequence over `B` is SDL consequence. -/
theorem entailsOn_true_iff {Γ : Theory (Formula Atom)} {φ : Formula Atom} :
    EntailsOn (fun _ => True) Γ φ ↔ Γ ⊨ φ :=
  ⟨fun h M w hΓ => h M w trivial hΓ, fun h M w _ hΓ => h M w hΓ⟩

/-- The consequence relation over `B` is **formal**: closed under uniform substitution. -/
def SubstClosed (B : Claim (narrow Atom)) : Prop :=
  ∀ (σ : Atom → Formula Atom) (Γ : Theory (Formula Atom)) (φ : Formula Atom),
    EntailsOn B Γ φ → EntailsOn B (Γ.image (Formula.subst σ)) (φ.subst σ)

/-- `B` is a *frame class*: whether a pointed model is in `B` does not depend on its
valuation. -/
def FrameClass (B : Claim (narrow Atom)) : Prop :=
  ∀ (M : Model Atom) (w : M.W) (val : M.W → Atom → Prop),
    B ⟨M, w⟩ → B ⟨{ M with val := val }, w⟩

/-- **Every frame class is formal.** -/
theorem substClosed_of_frameClass {B : Claim (narrow Atom)} (hB : FrameClass B) :
    SubstClosed B := by
  intro σ Γ φ h M w hBw hΓ
  refine (sat_subst M σ φ w).mpr (h (M.substModel σ) w (hB M w _ hBw) fun γ hγ => ?_)
  exact (sat_subst M σ γ w).mp (hΓ _ ⟨γ, hγ, rfl⟩)

/-- SDL itself (no narrowing) is formal. -/
theorem substClosed_all : SubstClosed (fun _ : (narrow Atom).Sit => True) :=
  substClosed_of_frameClass fun _ _ _ h => h

/-! ## "Ought" read as "is" -/

/-- The one-world model with valuation `v` whose world is its own only ideal alternative. In it
"it ought to be that φ" is true exactly when φ is (`sat_collapse_ought`): "ought" means "is". -/
def collapseModel (v : Atom → Prop) : Model Atom where
  W      := Unit
  R      := fun _ _ => True
  val    := fun _ => v
  serial := fun _ => ⟨(), trivial⟩

theorem sat_collapse_ought {v : Atom → Prop} {φ : Formula Atom} :
    sat (collapseModel v) () (.ought φ) ↔ sat (collapseModel v) () φ :=
  ⟨fun h => h () trivial, fun h u _ => by cases u; exact h⟩

/-- In a model whose valuation is the same at every world, every formula has the truth value it
has when "ought" is read as "is". -/
theorem sat_of_const_val (M : Model Atom) (v : Atom → Prop) (hv : ∀ w, M.val w = v)
    (φ : Formula Atom) (w : M.W) : sat M w φ ↔ sat (collapseModel v) () φ := by
  induction φ generalizing w with
  | atom a => exact Eq.to_iff (congrFun (hv w) a)
  | bot => exact Iff.rfl
  | neg φ ih => exact not_congr (ih w)
  | and φ ψ ihφ ihψ => exact and_congr (ihφ w) (ihψ w)
  | or φ ψ ihφ ihψ => exact or_congr (ihφ w) (ihψ w)
  | imp φ ψ ihφ ihψ => exact imp_congr (ihφ w) (ihψ w)
  | ought φ ih =>
    refine Iff.trans ?_ sat_collapse_ought.symm
    constructor
    · intro h
      obtain ⟨u, hu⟩ := M.serial w
      exact (ih u).mp (h u hu)
    · intro h u _
      exact (ih u).mpr h

open Classical in
/-- The substitution that replaces each atom by `¬⊥` (true) or `⊥` (false) according to the
valuation `v`. -/
noncomputable def constSubst (v : Atom → Prop) : Atom → Formula Atom :=
  fun a => if v a then .neg .bot else .bot

theorem sat_constSubst (M : Model Atom) (w : M.W) (v : Atom → Prop) (a : Atom) :
    sat M w (constSubst v a) ↔ v a := by
  unfold constSubst
  by_cases h : v a
  · rw [ite_eq_left h]
    exact ⟨fun _ => h, fun _ hf => hf⟩
  · rw [ite_eq_right h]
    exact ⟨False.elim, fun hv => absurd hv h⟩

/-- **Formal consequence is sound for "ought" read as "is".** Let `B` be a nonempty class of
situations whose consequence relation is formal. Whatever follows over `B` also follows when
"it ought to be that φ" means "φ", in every valuation. This holds for every premise set and every
conclusion. (A semantic form of Makinson's theorem for logics containing D.)

Proof: substitute `¬⊥` or `⊥` for each atom according to the valuation. Every world of every
model then has the same valuation, and with seriality "ought" can no longer tell any world from
the point. -/
theorem formal_sound_for_collapse {B : Claim (narrow Atom)} (hB : SubstClosed B)
    (hne : ∃ s, B s) {Γ : Theory (Formula Atom)} {φ : Formula Atom} (h : EntailsOn B Γ φ)
    (v : Atom → Prop) (hΓ : ∀ γ ∈ Γ, sat (collapseModel v) () γ) :
    sat (collapseModel v) () φ := by
  obtain ⟨⟨M, w⟩, hs⟩ := hne
  have key : ∀ ψ : Formula Atom,
      sat M w (ψ.subst (constSubst v)) ↔ sat (collapseModel v) () ψ := fun ψ =>
    (sat_subst M _ ψ w).trans (sat_of_const_val (M.substModel (constSubst v)) v
      (fun u => funext fun a => propext (sat_constSubst M u v a)) ψ w)
  refine (key φ).mp (hB _ Γ φ h M w hs fun γ' hγ' => ?_)
  obtain ⟨γ, hγ, rfl⟩ := hγ'
  exact (key γ).mpr (hΓ γ hγ)

/-- The one-world collapse model with the valuation of `(M, w)` has the same facts as
`(M, w)`. -/
theorem sameFacts_collapseModel (M : Model Atom) (w : M.W) :
    SameFacts M w (collapseModel (M.val w)) () :=
  rfl

/-- **A formal narrowing derives an ought only when its content already follows.** If over a
nonempty formal class `B` ought-free premises entail "it ought to be that ψ", with ψ ought-free,
then the premises entail ψ in SDL itself. -/
theorem formal_ought_entailed {B : Claim (narrow Atom)} (hB : SubstClosed B) (hne : ∃ s, B s)
    {Γ : Theory (Formula Atom)} {ψ : Formula Atom} (hΓ : ∀ γ ∈ Γ, γ.Descriptive)
    (hψ : ψ.Descriptive) (h : EntailsOn B Γ (.ought ψ)) : Γ ⊨ ψ := by
  intro M w hMw
  have hc : ∀ γ ∈ Γ, sat (collapseModel (M.val w)) () γ := fun γ hγ =>
    (locality (hΓ γ hγ) (sameFacts_collapseModel M w)).mp (hMw γ hγ)
  exact (locality hψ (sameFacts_collapseModel M w)).mpr
    (sat_collapse_ought.mp (formal_sound_for_collapse hB hne h _ hc))

/-- **No formal bridge.** No formal consequence relation over a nonempty class of (serial)
situations makes "it ought to be that p" follow from "q", for distinct atoms `q` and `p`.
(Substituting `¬⊥` for `q` and `⊥` for `p` would make `O ⊥` follow from a truth, which
seriality refutes.) -/
theorem no_formal_bridge {B : Claim (narrow Atom)} (hB : SubstClosed B) (hne : ∃ s, B s)
    {q p : Atom} (hqp : q ≠ p) : ¬ EntailsOn B {.atom q} (.ought (.atom p)) := by
  intro h
  have hq : ∀ γ ∈ ({.atom q} : Theory (Formula Atom)), γ.Descriptive := fun γ hγ => by
    have hγq : γ = .atom q := hγ
    subst hγq
    trivial
  have hent := formal_ought_entailed (ψ := .atom p) hB hne hq trivial h
  exact hent (collapseModel (fun a => a ≠ p)) () (Theory.forall_mem_singleton.mpr hqp) rfl

/-! ## The dilemma for positive oughts -/

/-- A substitution in one atom `x` that switches between two valuations: where `x` is true it
behaves like `v₁`, and where `x` is false like `v₀`. -/
noncomputable def switchSubst (x : Atom) (v₁ v₀ : Atom → Prop) : Atom → Formula Atom :=
  fun a => .or (.and (.atom x) (constSubst v₁ a)) (.and (.neg (.atom x)) (constSubst v₀ a))

theorem substModel_switch_pos {M : Model Atom} {u : M.W} {x : Atom} {v₁ v₀ : Atom → Prop}
    (hx : M.val u x) : (M.substModel (switchSubst x v₁ v₀)).val u = v₁ := by
  funext a
  apply propext
  show (M.val u x ∧ sat M u (constSubst v₁ a)) ∨ (¬ M.val u x ∧ sat M u (constSubst v₀ a)) ↔ v₁ a
  rw [sat_constSubst, sat_constSubst]
  exact ⟨fun h => h.elim (fun h => h.2) (fun h => absurd hx h.1), fun h => Or.inl ⟨hx, h⟩⟩

theorem substModel_switch_neg {M : Model Atom} {u : M.W} {x : Atom} {v₁ v₀ : Atom → Prop}
    (hx : ¬ M.val u x) : (M.substModel (switchSubst x v₁ v₀)).val u = v₀ := by
  funext a
  apply propext
  show (M.val u x ∧ sat M u (constSubst v₁ a)) ∨ (¬ M.val u x ∧ sat M u (constSubst v₀ a)) ↔ v₀ a
  rw [sat_constSubst, sat_constSubst]
  exact ⟨fun h => h.elim (fun h => absurd h.1 hx) (fun h => h.2), fun h => Or.inr ⟨hx, h⟩⟩

theorem sat_switch_pos {M : Model Atom} {u : M.W} {x : Atom} {v₁ v₀ : Atom → Prop}
    (hx : M.val u x) {γ : Formula Atom} (hγ : γ.Descriptive) :
    sat M u (γ.subst (switchSubst x v₁ v₀)) ↔ sat (collapseModel v₁) () γ :=
  (sat_subst M _ γ u).trans (locality hγ (substModel_switch_pos hx))

theorem sat_switch_neg {M : Model Atom} {u : M.W} {x : Atom} {v₁ v₀ : Atom → Prop}
    (hx : ¬ M.val u x) {γ : Formula Atom} (hγ : γ.Descriptive) :
    sat M u (γ.subst (switchSubst x v₁ v₀)) ↔ sat (collapseModel v₀) () γ :=
  (sat_subst M _ γ u).trans (locality hγ (substModel_switch_neg hx))

/-- Two valuations that disagree on a premise set show that there is an atom. -/
theorem nonempty_atom_of_ne {Γ : Theory (Formula Atom)} {v₁ v₀ : Atom → Prop}
    (h₁ : ∀ γ ∈ Γ, sat (collapseModel v₁) () γ) (h₀ : ¬ ∀ γ ∈ Γ, sat (collapseModel v₀) () γ) :
    Nonempty Atom :=
  Classical.byContradiction fun hA => h₀ (by
    have : v₀ = v₁ := funext fun a => absurd ⟨a⟩ hA
    rw [this]
    exact h₁)

/-- **A formal bridge to an ought collapses "ought" into "is".** Let `B` be a nonempty class of
situations with formal consequence. Suppose a satisfiable set of ought-free premises entails
"it ought to be that ψ" over `B`, where ψ is ought-free and not a logical truth. Then `B`
validates `φ → O φ` for every formula φ: "whatever is the case ought to be".

Proof: a valuation `v₁` makes the premises true, and a valuation `v₀` makes ψ false. By
`formal_sound_for_collapse`, `v₀` makes some premise false. Substituting for each atom a formula
in a single atom `x` that behaves like `v₁` where `x` is true and like `v₀` where it is false
turns the premises into `x` and ψ into `x`. So `x ⊨ O x` over `B`, and substituting φ for `x`
gives `φ ⊨ O φ`. -/
theorem formal_ought_collapse {B : Claim (narrow Atom)} (hB : SubstClosed B) (hne : ∃ s, B s)
    {Γ : Theory (Formula Atom)} {ψ : Formula Atom}
    (hΓ : ∀ γ ∈ Γ, γ.Descriptive) (hsat : HumesLaw.Satisfiable Γ)
    (hψ : ψ.Descriptive) (hnv : ¬ ((∅ : Theory (Formula Atom)) ⊨ ψ))
    (h : EntailsOn B Γ (.ought ψ)) (χ : Formula Atom) :
    EntailsOn B ∅ (.imp χ (.ought χ)) := by
  obtain ⟨M₁, w₁, h₁⟩ := hsat
  have hΓ₁ : ∀ γ ∈ Γ, sat (collapseModel (M₁.val w₁)) () γ := fun γ hγ =>
    (locality (hΓ γ hγ) (sameFacts_collapseModel M₁ w₁)).mp (h₁ γ hγ)
  obtain ⟨M₀, w₀, h₀⟩ : ∃ (M : Model Atom) (w : M.W), ¬ sat M w ψ :=
    Classical.byContradiction fun hc => hnv fun M w _ =>
      Classical.byContradiction fun hn => hc ⟨M, w, hn⟩
  have hψ₀ : ¬ sat (collapseModel (M₀.val w₀)) () ψ := fun hc =>
    h₀ ((locality hψ (sameFacts_collapseModel M₀ w₀)).mpr hc)
  have hΓ₀ : ¬ ∀ γ ∈ Γ, sat (collapseModel (M₀.val w₀)) () γ := fun hall =>
    hψ₀ (sat_collapse_ought.mp (formal_sound_for_collapse hB hne h _ hall))
  have x : Atom := Classical.choice (nonempty_atom_of_ne hΓ₁ hΓ₀)
  -- Step 1: `x ⊨ O x` over `B`.
  have hx : EntailsOn B {.atom x} (.ought (.atom x)) := by
    intro M w hBw hprem
    have hxw : M.val w x := hprem (.atom x) rfl
    have hO := hB (switchSubst x (M₁.val w₁) (M₀.val w₀)) Γ (.ought ψ) h M w hBw
      (fun γ' hγ' => by
        obtain ⟨γ, hγ, rfl⟩ := hγ'
        exact (sat_switch_pos hxw (hΓ γ hγ)).mpr (hΓ₁ γ hγ))
    intro u hu
    apply Classical.byContradiction
    intro hxu
    exact hψ₀ ((sat_switch_neg hxu hψ).mp (hO u hu))
  -- Step 2: substitute `χ` for `x`.
  intro M w hBw _ hχ
  apply hB (fun _ => χ) {.atom x} (.ought (.atom x)) hx M w hBw
  intro γ' hγ'
  obtain ⟨γ, hγ, rfl⟩ := hγ'
  have hγx : γ = .atom x := hγ
  subst hγx
  exact hχ

/-- **What the collapse costs.** If `B` validates "whatever is the case ought to be", then at
every situation in `B`, "it ought to be that φ" is true exactly when φ is. (Seriality turns
`¬ φ → O ¬ φ` into `O φ → φ`.) -/
theorem collapse_ought_iff {B : Claim (narrow Atom)}
    (hcol : ∀ χ : Formula Atom, EntailsOn B ∅ (.imp χ (.ought χ)))
    {M : Model Atom} {w : M.W} (hBw : B ⟨M, w⟩) (χ : Formula Atom) :
    sat M w (.ought χ) ↔ sat M w χ := by
  constructor
  · intro hO
    apply Classical.byContradiction
    intro hn
    have hOn : sat M w (.ought (.neg χ)) :=
      hcol (.neg χ) M w hBw (fun _ h => absurd h Theory.not_mem_empty) hn
    obtain ⟨v, hv⟩ := M.serial w
    exact hOn v hv (hO v hv)
  · exact hcol χ M w hBw (fun _ h => absurd h Theory.not_mem_empty)

/-- Hence, in the setting narrowed to `B`, every formula is purely factual: its truth at a
situation of `B` depends only on which atoms are true there. -/
theorem collapse_all_factual {B : Claim (narrow Atom)}
    (hcol : ∀ χ : Formula Atom, EntailsOn B ∅ (.imp χ (.ought χ))) (φ : Formula Atom) :
    Factual (X := (narrow Atom).restrict B) (restrictClaim B (claim φ)) := by
  intro s t hst
  show sat s.1.1 s.1.2 φ ↔ sat t.1.1 t.1.2 φ
  induction φ with
  | atom a => exact Eq.to_iff (congrFun hst a)
  | bot => exact Iff.rfl
  | neg φ ih => exact not_congr ih
  | and φ ψ ihφ ihψ => exact and_congr ihφ ihψ
  | or φ ψ ihφ ihψ => exact or_congr ihφ ihψ
  | imp φ ψ ihφ ihψ => exact imp_congr ihφ ihψ
  | ought φ ih =>
    exact (collapse_ought_iff hcol s.2 φ).trans (ih.trans (collapse_ought_iff hcol t.2 φ).symm)

/-- **Nothing does real work.** If `B` validates "whatever is the case ought to be", then in the
setting narrowed to `B` no formula's "ought" does real work in any situation. -/
theorem collapse_nothing_works {B : Claim (narrow Atom)}
    (hcol : ∀ χ : Formula Atom, EntailsOn B ∅ (.imp χ (.ought χ))) (φ : Formula Atom)
    (s : ((narrow Atom).restrict B).Sit) :
    ¬ DoesWorkAt (X := (narrow Atom).restrict B) (restrictClaim B (claim φ)) s :=
  not_doesWorkAt_of_factual (collapse_all_factual hcol φ) s

/-- **The formality dilemma.** Narrow SDL's situations to a nonempty class `B`. Suppose that over
`B` a satisfiable set of ought-free premises entails "it ought to be that ψ", where ψ is
ought-free and not a logical truth. Then either consequence over `B` is not closed under uniform
substitution, or `B` validates "whatever is the case ought to be", and then no "ought" does real
work in any situation of `B`. -/
theorem formality_dilemma {B : Claim (narrow Atom)} (hne : ∃ s, B s)
    {Γ : Theory (Formula Atom)} {ψ : Formula Atom}
    (hΓ : ∀ γ ∈ Γ, γ.Descriptive) (hsat : HumesLaw.Satisfiable Γ)
    (hψ : ψ.Descriptive) (hnv : ¬ ((∅ : Theory (Formula Atom)) ⊨ ψ))
    (h : EntailsOn B Γ (.ought ψ)) :
    ¬ SubstClosed B ∨
      ((∀ χ : Formula Atom, EntailsOn B ∅ (.imp χ (.ought χ))) ∧
        ∀ (φ : Formula Atom) (s : ((narrow Atom).restrict B).Sit),
          ¬ DoesWorkAt (X := (narrow Atom).restrict B) (restrictClaim B (claim φ)) s) := by
  by_cases hB : SubstClosed B
  · have hcol := formal_ought_collapse hB hne hΓ hsat hψ hnv h
    exact Or.inr ⟨hcol, collapse_nothing_works hcol⟩
  · exact Or.inl hB

/-! ## The dilemma for negative oughts -/

/-- **A formal bridge to a negative ought collapses "ought" into "is" the other way.** Let `B` be
a nonempty class of situations with formal consequence. Suppose a satisfiable set of ought-free
premises entails "it is not the case that it ought to be that ψ" over `B`, where ψ is
ought-free and its negation is not a logical truth. (This is the form of "p cannot be done,
therefore it is not the case that p ought to be done".) Then `B` validates `O φ → φ` for every
formula φ: "whatever ought to be is the case". -/
theorem formal_negative_ought_collapse {B : Claim (narrow Atom)} (hB : SubstClosed B)
    (hne : ∃ s, B s) {Γ : Theory (Formula Atom)} {ψ : Formula Atom}
    (hΓ : ∀ γ ∈ Γ, γ.Descriptive) (hsat : HumesLaw.Satisfiable Γ)
    (hψ : ψ.Descriptive) (hnv : ¬ ((∅ : Theory (Formula Atom)) ⊨ .neg ψ))
    (h : EntailsOn B Γ (.neg (.ought ψ))) (χ : Formula Atom) :
    EntailsOn B ∅ (.imp (.ought χ) χ) := by
  obtain ⟨M₁, w₁, h₁⟩ := hsat
  have hΓ₁ : ∀ γ ∈ Γ, sat (collapseModel (M₁.val w₁)) () γ := fun γ hγ =>
    (locality (hΓ γ hγ) (sameFacts_collapseModel M₁ w₁)).mp (h₁ γ hγ)
  obtain ⟨M₀, w₀, h₀⟩ : ∃ (M : Model Atom) (w : M.W), sat M w ψ :=
    Classical.byContradiction fun hc => hnv fun M w _ hψw => hc ⟨M, w, hψw⟩
  have hψ₀ : sat (collapseModel (M₀.val w₀)) () ψ :=
    (locality hψ (sameFacts_collapseModel M₀ w₀)).mp h₀
  have hΓ₀ : ¬ ∀ γ ∈ Γ, sat (collapseModel (M₀.val w₀)) () γ := fun hall =>
    formal_sound_for_collapse hB hne h _ hall (sat_collapse_ought.mpr hψ₀)
  have x : Atom := Classical.choice (nonempty_atom_of_ne hΓ₁ hΓ₀)
  -- Step 1: `x ⊨ ¬ O ¬ x` over `B`.
  have hx : EntailsOn B {.atom x} (.neg (.ought (.neg (.atom x)))) := by
    intro M w hBw hprem hOnx
    have hxw : M.val w x := hprem (.atom x) rfl
    apply hB (switchSubst x (M₁.val w₁) (M₀.val w₀)) Γ (.neg (.ought ψ)) h M w hBw
      (fun γ' hγ' => by
        obtain ⟨γ, hγ, rfl⟩ := hγ'
        exact (sat_switch_pos hxw (hΓ γ hγ)).mpr (hΓ₁ γ hγ))
    intro u hu
    exact (sat_switch_neg (hOnx u hu) hψ).mpr hψ₀
  -- Step 2: substitute `¬ χ` for `x`.
  intro M w hBw _ hOχ
  apply Classical.byContradiction
  intro hnχ
  apply hB (fun _ => .neg χ) {.atom x} (.neg (.ought (.neg (.atom x)))) hx M w hBw
  · intro γ' hγ'
    obtain ⟨γ, hγ, rfl⟩ := hγ'
    have hγx : γ = .atom x := hγ
    subst hγx
    exact hnχ
  · intro u hu hnu
    exact hnu (hOχ u hu)

/-- **The formality dilemma for negative oughts.** A narrowing in which satisfiable ought-free
premises entail "it is not the case that it ought to be that ψ", with ψ ought-free and `¬ ψ` not
a logical truth, either is not closed under uniform substitution or validates "whatever ought to
be is the case". -/
theorem formality_dilemma_negative {B : Claim (narrow Atom)} (hne : ∃ s, B s)
    {Γ : Theory (Formula Atom)} {ψ : Formula Atom}
    (hΓ : ∀ γ ∈ Γ, γ.Descriptive) (hsat : HumesLaw.Satisfiable Γ)
    (hψ : ψ.Descriptive) (hnv : ¬ ((∅ : Theory (Formula Atom)) ⊨ .neg ψ))
    (h : EntailsOn B Γ (.neg (.ought ψ))) :
    ¬ SubstClosed B ∨ ∀ χ : Formula Atom, EntailsOn B ∅ (.imp (.ought χ) χ) := by
  by_cases hB : SubstClosed B
  · exact Or.inr (formal_negative_ought_collapse hB hne hΓ hsat hψ hnv h)
  · exact Or.inl hB

/-! ## Both horns are inhabited -/

/-- The bridge principle "if `q`, then it ought to be that `p`", built into the situations. -/
def bridgeNarrowing (q p : Atom) : Claim (narrow Atom) :=
  claim (.imp (.atom q) (.ought (.atom p)))

theorem bridgeNarrowing_nonempty (q p : Atom) : ∃ s, bridgeNarrowing q p s :=
  ⟨⟨allTrue, ()⟩, fun _ _ _ => trivial⟩

/-- Over the bridge narrowing, "it ought to be that `p`" follows from "`q`". -/
theorem bridgeNarrowing_valid (q p : Atom) :
    EntailsOn (bridgeNarrowing q p) {.atom q} (.ought (.atom p)) :=
  fun _ _ hB hq => hB (hq _ rfl)

/-- **Horn 1.** For distinct atoms, the bridge narrowing is not formal. -/
theorem bridgeNarrowing_not_formal {q p : Atom} (hqp : q ≠ p) :
    ¬ SubstClosed (bridgeNarrowing q p) :=
  fun hB => no_formal_bridge hB (bridgeNarrowing_nonempty q p) hqp (bridgeNarrowing_valid q p)

/-- The pointed models in which every world is its own only ideal alternative. -/
def identityFrames : Claim (narrow Atom) :=
  fun s => ∀ u v : s.1.W, s.1.R u v ↔ u = v

theorem identityFrames_nonempty : ∃ s, identityFrames (Atom := Atom) s :=
  ⟨⟨allTrue, ()⟩, fun _ _ => ⟨fun _ => rfl, fun _ => trivial⟩⟩

theorem identityFrames_substClosed : SubstClosed (Atom := Atom) identityFrames :=
  substClosed_of_frameClass fun _ _ _ h => h

/-- Over the identity frames, "it ought to be that `p`" follows from "`p`". -/
theorem identityFrames_bridge (p : Atom) :
    EntailsOn identityFrames {.atom p} (.ought (.atom p)) := by
  intro M w hB hp v hv
  have hwv : w = v := (hB w v).mp hv
  subst hwv
  exact hp _ rfl

/-- **Horn 2.** The identity frames are formal, and they validate "whatever is the case ought to
be". -/
theorem identityFrames_collapse (χ : Formula Atom) :
    EntailsOn identityFrames ∅ (.imp χ (.ought χ)) := by
  intro M w hB _ hχ v hv
  have hwv : w = v := (hB w v).mp hv
  subst hwv
  exact hχ

/-- The pointed models whose ideality relation is reflexive. -/
def reflexiveFrames : Claim (narrow Atom) :=
  fun s => ∀ u : s.1.W, s.1.R u u

theorem reflexiveFrames_nonempty : ∃ s, reflexiveFrames (Atom := Atom) s :=
  ⟨⟨allTrue, ()⟩, fun _ => trivial⟩

theorem reflexiveFrames_substClosed : SubstClosed (Atom := Atom) reflexiveFrames :=
  substClosed_of_frameClass fun _ _ _ h => h

/-- Over the reflexive frames, "it is not the case that it ought to be that `p`" follows from
"not `p`". -/
theorem reflexiveFrames_bridge (p : Atom) :
    EntailsOn reflexiveFrames {.neg (.atom p)} (.neg (.ought (.atom p))) :=
  fun _ w hB hp hO => hp _ rfl (hO w (hB w))

/-- The reflexive frames are formal, and they validate "whatever ought to be is the case". -/
theorem reflexiveFrames_collapse (χ : Formula Atom) :
    EntailsOn reflexiveFrames ∅ (.imp (.ought χ) χ) :=
  fun _ w hB _ hO => hO w (hB w)

end HumesLaw.Barrier.Formality
