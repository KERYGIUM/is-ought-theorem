/-
Copyright (c) 2026. Released under the MIT license.
-/
import HumesLaw.Barrier.Formality

/-!
# Formality for every possible-situations reading of "ought"

`HumesLaw.Barrier.Formality` proves the formality dilemma for Standard Deontic Logic. This file
proves it for every logic of the following kind, with no condition on how "ought" behaves:

* the language is built from atoms by the classical connectives and by any family of one-place
  operators, indexed by a type `Op` (for instance "ought", "can", "it will be that");
* a model has worlds, a valuation of the atoms, and for each operator `k` and world `w` an
  arbitrary condition `N k w` on sets of worlds; `box k φ` is true at `w` iff the set of worlds
  where `φ` is true satisfies `N k w`.

This is neighbourhood semantics: the truth of "ought φ" at a world depends only on that world
and on which worlds make φ true. No seriality, closure under logical consequence, aggregation
or other deontic principle is assumed. The Kripke semantics of Standard Deontic Logic is the
special case where `N k w X` says that every ideal alternative of `w` is in `X` (`sat_ofSDL`).

Main results, for any designated operator `o` read as "ought":

* `formal_ought_entailed`: if consequence over a class of situations is closed under uniform
  substitution and makes "it ought to be that ψ" follow from premises without operators, then
  ψ already follows from those premises by classical logic, or "it ought to be that ⊥" holds
  at every situation of the class.
* `no_formal_bridge`: so over a nonempty formal class that does not make a contradiction
  obligatory, "it ought to be that p" never follows from "q" for distinct atoms.
* `formality_trilemma`: a narrowing of the situations over which satisfiable premises without
  operators entail "it ought to be that ψ", with ψ without operators and not a tautology, is
  not closed under uniform substitution, or validates "it ought to be that ⊥", or validates
  `φ → O φ` for every φ ("whatever is the case ought to be").
* `collapse_ought_iff`: together with `O φ → ¬ O ¬ φ`, that principle makes "it ought to be
  that φ" and φ agree at every situation of the class.
* `formality_trilemma_negative`: the same for negative conclusions "it is not the case that it
  ought to be that ψ", with "it is not the case that it ought to be that ⊤" and `O φ → φ`
  ("whatever ought to be is the case") as the other two horns.

All horns are inhabited: `bridgeNarrowing_not_formal`, `everythingOught_*`,
`oughtIsIs_*`, `nothingOught_*`.
-/

namespace HumesLaw.Intensional

open HumesLaw HumesLaw.Barrier

/-! ## Language and semantics -/

/-- Formulas over atoms `Atom`, with the classical connectives and one-place operators indexed
by `Op`. -/
inductive Formula (Atom Op : Type) : Type where
  /-- An atomic sentence. -/
  | atom : Atom → Formula Atom Op
  /-- Falsum, `⊥`. -/
  | bot  : Formula Atom Op
  /-- Negation. -/
  | neg  : Formula Atom Op → Formula Atom Op
  /-- Conjunction. -/
  | and  : Formula Atom Op → Formula Atom Op → Formula Atom Op
  /-- Disjunction. -/
  | or   : Formula Atom Op → Formula Atom Op → Formula Atom Op
  /-- Material implication. -/
  | imp  : Formula Atom Op → Formula Atom Op → Formula Atom Op
  /-- The operator `k` applied to a formula. -/
  | box  : Op → Formula Atom Op → Formula Atom Op

variable {Atom Op : Type}

/-- A model: worlds, a valuation, and for each operator `k` and world `w` a condition
`N k w` on sets of worlds. -/
structure Model (Atom Op : Type) where
  /-- The worlds. -/
  W   : Type
  /-- `N k w X`: the operator `k` applied to a sentence true exactly at the worlds in `X` is
  true at `w`. -/
  N   : Op → W → (W → Prop) → Prop
  /-- `val w a`: atom `a` is true at `w`. -/
  val : W → Atom → Prop

/-- Truth at a world. `box k φ` is true at `w` iff the set of worlds where `φ` is true satisfies
`N k w`. -/
def sat (M : Model Atom Op) : M.W → Formula Atom Op → Prop
  | w, .atom a  => M.val w a
  | _, .bot     => False
  | w, .neg φ   => ¬ sat M w φ
  | w, .and φ ψ => sat M w φ ∧ sat M w ψ
  | w, .or φ ψ  => sat M w φ ∨ sat M w ψ
  | w, .imp φ ψ => sat M w φ → sat M w ψ
  | w, .box k φ => M.N k w (fun u => sat M u φ)

/-- A formula is *Boolean* if it contains no operator. -/
def Formula.Boolean : Formula Atom Op → Prop
  | .atom _  => True
  | .bot     => True
  | .neg φ   => φ.Boolean
  | .and φ ψ => φ.Boolean ∧ ψ.Boolean
  | .or φ ψ  => φ.Boolean ∧ ψ.Boolean
  | .imp φ ψ => φ.Boolean ∧ ψ.Boolean
  | .box _ _ => False

/-- Classical truth under a valuation of the atoms (operators are read as false; the function is
used only for Boolean formulas). -/
def eval (v : Atom → Prop) : Formula Atom Op → Prop
  | .atom a  => v a
  | .bot     => False
  | .neg φ   => ¬ eval v φ
  | .and φ ψ => eval v φ ∧ eval v ψ
  | .or φ ψ  => eval v φ ∨ eval v ψ
  | .imp φ ψ => eval v φ → eval v ψ
  | .box _ _ => False

/-- A Boolean formula is true at a world iff it is classically true under that world's
valuation. -/
theorem sat_boolean {φ : Formula Atom Op} (hφ : φ.Boolean) (M : Model Atom Op) (w : M.W) :
    sat M w φ ↔ eval (M.val w) φ := by
  induction φ with
  | atom _ => exact Iff.rfl
  | bot => exact Iff.rfl
  | neg φ ih => exact not_congr (ih hφ)
  | and φ ψ ihφ ihψ => exact and_congr (ihφ hφ.1) (ihψ hφ.2)
  | or φ ψ ihφ ihψ => exact or_congr (ihφ hφ.1) (ihψ hφ.2)
  | imp φ ψ ihφ ihψ => exact imp_congr (ihφ hφ.1) (ihψ hφ.2)
  | box _ _ _ => exact hφ.elim

/-- Equivalent formulas can be exchanged under any operator: the truth of `box k φ` depends only
on where `φ` is true. -/
theorem sat_box_congr (M : Model Atom Op) (k : Op) (w : M.W) {φ ψ : Formula Atom Op}
    (h : ∀ u, sat M u φ ↔ sat M u ψ) : sat M w (.box k φ) ↔ sat M w (.box k ψ) := by
  have heq : (fun u => sat M u φ) = (fun u => sat M u ψ) := funext fun u => propext (h u)
  exact Iff.of_eq (congrArg (M.N k w) heq)

/-! ## Standard Deontic Logic is a special case -/

/-- The formulas of Standard Deontic Logic, read in the general language with one operator. -/
def ofSDL : HumesLaw.Formula Atom → Formula Atom Unit
  | .atom a    => .atom a
  | .bot       => .bot
  | .neg φ     => .neg (ofSDL φ)
  | .and φ ψ   => .and (ofSDL φ) (ofSDL ψ)
  | .or φ ψ    => .or (ofSDL φ) (ofSDL ψ)
  | .imp φ ψ   => .imp (ofSDL φ) (ofSDL ψ)
  | .ought φ   => .box () (ofSDL φ)

/-- A Kripke model of Standard Deontic Logic, read as a neighbourhood model: "ought" holds of a
set of worlds at `w` iff every ideal alternative of `w` is in it. -/
def ofKripke (M : HumesLaw.Model Atom) : Model Atom Unit where
  W   := M.W
  N   := fun _ w X => ∀ v, M.R w v → X v
  val := M.val

/-- **Kripke semantics is a special case.** A formula of Standard Deontic Logic is true at a
world of a Kripke model iff its translation is true there in the corresponding neighbourhood
model. -/
theorem sat_ofSDL (M : HumesLaw.Model Atom) (φ : HumesLaw.Formula Atom) (w : M.W) :
    HumesLaw.sat M w φ ↔ sat (ofKripke M) w (ofSDL φ) := by
  induction φ generalizing w with
  | atom _ => exact Iff.rfl
  | bot => exact Iff.rfl
  | neg φ ih => exact not_congr (ih w)
  | and φ ψ ihφ ihψ => exact and_congr (ihφ w) (ihψ w)
  | or φ ψ ihφ ihψ => exact or_congr (ihφ w) (ihψ w)
  | imp φ ψ ihφ ihψ => exact imp_congr (ihφ w) (ihψ w)
  | ought φ ih =>
    exact ⟨fun h v hv => (ih v).mp (h v hv), fun h v hv => (ih v).mpr (h v hv)⟩

/-! ## Substitution and narrowing -/

/-- Uniform substitution: replace every atom `a` by the formula `σ a`. -/
def Formula.subst (σ : Atom → Formula Atom Op) : Formula Atom Op → Formula Atom Op
  | .atom a  => σ a
  | .bot     => .bot
  | .neg φ   => .neg (φ.subst σ)
  | .and φ ψ => .and (φ.subst σ) (ψ.subst σ)
  | .or φ ψ  => .or (φ.subst σ) (ψ.subst σ)
  | .imp φ ψ => .imp (φ.subst σ) (ψ.subst σ)
  | .box k φ => .box k (φ.subst σ)

/-- The model `M` with every atom `a` re-valued as the truth value of `σ a`. -/
def Model.substModel (M : Model Atom Op) (σ : Atom → Formula Atom Op) : Model Atom Op :=
  { M with val := fun w a => sat M w (σ a) }

/-- **Substitution lemma.** -/
theorem sat_subst (M : Model Atom Op) (σ : Atom → Formula Atom Op) (φ : Formula Atom Op)
    (w : M.W) : sat M w (φ.subst σ) ↔ sat (M.substModel σ) w φ := by
  induction φ generalizing w with
  | atom _ => exact Iff.rfl
  | bot => exact Iff.rfl
  | neg φ ih => exact not_congr (ih w)
  | and φ ψ ihφ ihψ => exact and_congr (ihφ w) (ihψ w)
  | or φ ψ ihφ ihψ => exact or_congr (ihφ w) (ihψ w)
  | imp φ ψ ihφ ihψ => exact imp_congr (ihφ w) (ihψ w)
  | box k φ ih =>
    have heq : (fun u => sat M u (φ.subst σ)) = (fun u => sat (M.substModel σ) u φ) :=
      funext fun u => propext (ih u)
    exact Iff.of_eq (congrArg (M.N k w) heq)

/-- The situations: pointed models. Two have the same facts iff the same atoms are true at
their points. -/
def situations (Atom Op : Type) : Setting.{1} where
  Sit       := (M : Model Atom Op) × M.W
  sameFacts := fun s t => s.1.val s.2 = t.1.val t.2

/-- The claim a formula expresses. -/
def claim (φ : Formula Atom Op) : Claim (situations Atom Op) := fun s => sat s.1 s.2 φ

/-- Consequence over the situations in a class `B` only. -/
def EntailsOn (B : Claim (situations Atom Op)) (Γ : Theory (Formula Atom Op))
    (φ : Formula Atom Op) : Prop :=
  ∀ (M : Model Atom Op) (w : M.W), B ⟨M, w⟩ → (∀ γ ∈ Γ, sat M w γ) → sat M w φ

/-- Consequence over `B` is validity over the situations where `B` holds, in the sense of the
abstract core. -/
theorem entailsOn_iff_validOn {B : Claim (situations Atom Op)} {Γ : Theory (Formula Atom Op)}
    {φ : Formula Atom Op} : EntailsOn B Γ φ ↔ ValidOn B (Γ.image claim) (claim φ) := by
  constructor
  · intro h s hB hs
    exact h s.1 s.2 hB ((Theory.forall_mem_image (f := claim) (P := fun c => c s)).mp hs)
  · intro h M w hB hs
    exact h ⟨M, w⟩ hB ((Theory.forall_mem_image (f := claim) (P := fun c => c ⟨M, w⟩)).mpr hs)

/-- Consequence over `B` is **formal**: closed under uniform substitution. -/
def SubstClosed (B : Claim (situations Atom Op)) : Prop :=
  ∀ (σ : Atom → Formula Atom Op) (Γ : Theory (Formula Atom Op)) (φ : Formula Atom Op),
    EntailsOn B Γ φ → EntailsOn B (Γ.image (Formula.subst σ)) (φ.subst σ)

/-- `B` is a *frame class*: membership does not depend on the valuation. -/
def FrameClass (B : Claim (situations Atom Op)) : Prop :=
  ∀ (M : Model Atom Op) (w : M.W) (val : M.W → Atom → Prop),
    B ⟨M, w⟩ → B ⟨{ M with val := val }, w⟩

/-- **Every frame class is formal.** In particular, consequence over all models is formal. -/
theorem substClosed_of_frameClass {B : Claim (situations Atom Op)} (hB : FrameClass B) :
    SubstClosed B := by
  intro σ Γ φ h M w hBw hΓ
  refine (sat_subst M σ φ w).mpr (h (M.substModel σ) w (hB M w _ hBw) fun γ hγ => ?_)
  exact (sat_subst M σ γ w).mp (hΓ _ ⟨γ, hγ, rfl⟩)

/-! ## Two substitutions -/

open Classical in
/-- Replace each atom by `¬⊥` or `⊥` according to the valuation `v`. -/
noncomputable def constSubst (v : Atom → Prop) : Atom → Formula Atom Op :=
  fun a => if v a then .neg .bot else .bot

theorem sat_constSubst (M : Model Atom Op) (w : M.W) (v : Atom → Prop) (a : Atom) :
    sat M w (constSubst v a) ↔ v a := by
  unfold constSubst
  by_cases h : v a
  · rw [ite_eq_left h]
    exact ⟨fun _ => h, fun _ hf => hf⟩
  · rw [ite_eq_right h]
    exact ⟨False.elim, fun hv => absurd hv h⟩

/-- After the constant substitution for `v`, a Boolean formula has, at every world, the truth
value `v` gives it. -/
theorem sat_constSubst_boolean {γ : Formula Atom Op} (hγ : γ.Boolean) (v : Atom → Prop)
    (M : Model Atom Op) (w : M.W) : sat M w (γ.subst (constSubst v)) ↔ eval v γ := by
  have hval : (M.substModel (constSubst v)).val w = v :=
    funext fun a => propext (sat_constSubst M w v a)
  exact (sat_subst M _ γ w).trans ((sat_boolean hγ (M.substModel (constSubst v)) w).trans
    (Iff.of_eq (congrArg (fun v' => eval v' γ) hval)))

/-- A substitution in one atom `x`: where `x` is true it behaves like `v₁`, and where `x` is
false like `v₀`. -/
noncomputable def switchSubst (x : Atom) (v₁ v₀ : Atom → Prop) : Atom → Formula Atom Op :=
  fun a => .or (.and (.atom x) (constSubst v₁ a)) (.and (.neg (.atom x)) (constSubst v₀ a))

theorem sat_switch_pos {M : Model Atom Op} {u : M.W} {x : Atom} {v₁ v₀ : Atom → Prop}
    (hx : M.val u x) {γ : Formula Atom Op} (hγ : γ.Boolean) :
    sat M u (γ.subst (switchSubst x v₁ v₀)) ↔ eval v₁ γ := by
  have hval : (M.substModel (switchSubst x v₁ v₀)).val u = v₁ := by
    funext a
    apply propext
    show (M.val u x ∧ sat M u (constSubst v₁ a)) ∨ (¬ M.val u x ∧ sat M u (constSubst v₀ a)) ↔
      v₁ a
    rw [sat_constSubst, sat_constSubst]
    exact ⟨fun h => h.elim (fun h => h.2) (fun h => absurd hx h.1), fun h => Or.inl ⟨hx, h⟩⟩
  exact (sat_subst M _ γ u).trans ((sat_boolean hγ (M.substModel (switchSubst x v₁ v₀)) u).trans
    (Iff.of_eq (congrArg (fun v' => eval v' γ) hval)))

theorem sat_switch_neg {M : Model Atom Op} {u : M.W} {x : Atom} {v₁ v₀ : Atom → Prop}
    (hx : ¬ M.val u x) {γ : Formula Atom Op} (hγ : γ.Boolean) :
    sat M u (γ.subst (switchSubst x v₁ v₀)) ↔ eval v₀ γ := by
  have hval : (M.substModel (switchSubst x v₁ v₀)).val u = v₀ := by
    funext a
    apply propext
    show (M.val u x ∧ sat M u (constSubst v₁ a)) ∨ (¬ M.val u x ∧ sat M u (constSubst v₀ a)) ↔
      v₀ a
    rw [sat_constSubst, sat_constSubst]
    exact ⟨fun h => h.elim (fun h => absurd h.1 hx) (fun h => h.2), fun h => Or.inr ⟨hx, h⟩⟩
  exact (sat_subst M _ γ u).trans ((sat_boolean hγ (M.substModel (switchSubst x v₁ v₀)) u).trans
    (Iff.of_eq (congrArg (fun v' => eval v' γ) hval)))

/-- Two valuations that disagree on a set of formulas show that there is an atom. -/
theorem nonempty_atom {Γ : Theory (Formula Atom Op)} {v₁ v₀ : Atom → Prop}
    (h₁ : ∀ γ ∈ Γ, eval v₁ γ) (h₀ : ¬ ∀ γ ∈ Γ, eval v₀ γ) : Nonempty Atom :=
  Classical.byContradiction fun hA => h₀ (by
    have : v₀ = v₁ := funext fun a => absurd ⟨a⟩ hA
    rw [this]
    exact h₁)

/-! ## Positive oughts -/

section Positive

variable (o : Op)

/-- **A formal narrowing derives an ought only from premises that already imply its content,
unless it makes a contradiction obligatory.** If consequence over `B` is formal and Boolean
premises `Γ` entail "it ought to be that ψ" over `B`, with ψ Boolean, then every valuation
that makes `Γ` true makes ψ true, or "it ought to be that ⊥" holds at every situation of `B`.

Proof: if some valuation makes `Γ` true and ψ false, substitute `¬⊥` or `⊥` for each atom
according to it. The premises become true everywhere and ψ false everywhere, so "it ought to be
that ⊥" follows over `B`. -/
theorem formal_ought_entailed {B : Claim (situations Atom Op)} (hB : SubstClosed B)
    {Γ : Theory (Formula Atom Op)} {ψ : Formula Atom Op}
    (hΓ : ∀ γ ∈ Γ, γ.Boolean) (hψ : ψ.Boolean) (h : EntailsOn B Γ (.box o ψ)) :
    (∀ v : Atom → Prop, (∀ γ ∈ Γ, eval v γ) → eval v ψ) ∨ EntailsOn B ∅ (.box o .bot) := by
  by_cases hA : ∃ v : Atom → Prop, (∀ γ ∈ Γ, eval v γ) ∧ ¬ eval v ψ
  · right
    obtain ⟨v, hvΓ, hvψ⟩ := hA
    intro M w hBw _
    have hO := hB (constSubst v) Γ (.box o ψ) h M w hBw fun γ' hγ' => by
      obtain ⟨γ, hγ, rfl⟩ := hγ'
      exact (sat_constSubst_boolean (hΓ γ hγ) v M w).mpr (hvΓ γ hγ)
    exact (sat_box_congr M o w (ψ := .bot) fun u =>
      ⟨fun h' => hvψ ((sat_constSubst_boolean hψ v M u).mp h'), False.elim⟩).mp hO
  · left
    exact fun v hv => Classical.byContradiction fun hn => hA ⟨v, hv, hn⟩

/-- **No formal bridge.** Over a nonempty class of situations whose consequence is formal and
at which no contradiction is obligatory, "it ought to be that `p`" does not follow from "`q`"
for distinct atoms. -/
theorem no_formal_bridge {B : Claim (situations Atom Op)} (hB : SubstClosed B)
    (hne : ∃ s, B s) (hD : EntailsOn B ∅ (.neg (.box o .bot))) {q p : Atom} (hqp : q ≠ p) :
    ¬ EntailsOn B {.atom q} (.box o (.atom p)) := by
  intro h
  have hq : ∀ γ ∈ ({.atom q} : Theory (Formula Atom Op)), γ.Boolean := fun γ hγ => by
    have hγq : γ = .atom q := hγ
    subst hγq
    trivial
  rcases formal_ought_entailed o (ψ := .atom p) hB hq trivial h with hent | hbot
  · exact hent (fun a => a ≠ p) (fun γ hγ => by
      have hγq : γ = .atom q := hγ
      subst hγq
      exact hqp) rfl
  · obtain ⟨⟨M, w⟩, hs⟩ := hne
    have hnil : ∀ γ ∈ (∅ : Theory (Formula Atom Op)), sat M w γ :=
      fun _ h => absurd h Theory.not_mem_empty
    exact hD M w hs hnil (hbot M w hs hnil)

/-- **The formality trilemma.** Narrow the situations to a class `B`. Suppose that over `B` a
satisfiable set of Boolean premises entails "it ought to be that ψ", where ψ is Boolean and not a
tautology. Then either consequence over `B` is not closed under uniform substitution, or `B`
validates "it ought to be that ⊥", or `B` validates `φ → O φ` for every φ: "whatever is the case
ought to be".

Proof: by `formal_ought_entailed`, either the second horn holds, or every valuation making the
premises true makes ψ true. Then a valuation `v₁` makes the premises and ψ true and a valuation
`v₀` makes ψ and some premise false. Substituting for each atom a formula in one atom `x` that
behaves like `v₁` where `x` is true and like `v₀` where it is false turns the premises into `x`
and ψ into a formula true exactly where `x` is. So `x ⊨ O x` over `B`, and substituting φ for
`x` gives `φ ⊨ O φ`. -/
theorem formality_trilemma {B : Claim (situations Atom Op)}
    {Γ : Theory (Formula Atom Op)} {ψ : Formula Atom Op}
    (hΓ : ∀ γ ∈ Γ, γ.Boolean) (hsat : ∃ v : Atom → Prop, ∀ γ ∈ Γ, eval v γ)
    (hψ : ψ.Boolean) (hnv : ∃ v : Atom → Prop, ¬ eval v ψ)
    (h : EntailsOn B Γ (.box o ψ)) :
    ¬ SubstClosed B ∨ EntailsOn B ∅ (.box o .bot) ∨
      ∀ χ : Formula Atom Op, EntailsOn B ∅ (.imp χ (.box o χ)) := by
  refine (Classical.em (SubstClosed B)).elim (fun hB => Or.inr ?_) (fun hB => Or.inl hB)
  refine (formal_ought_entailed o hB hΓ hψ h).elim (fun hent => Or.inr ?_)
    (fun hbot => Or.inl hbot)
  obtain ⟨v₁, h₁⟩ := hsat
  obtain ⟨v₀, h₀⟩ := hnv
  have hψ₁ : eval v₁ ψ := hent v₁ h₁
  have hΓ₀ : ¬ ∀ γ ∈ Γ, eval v₀ γ := fun hall => h₀ (hent v₀ hall)
  have x : Atom := Classical.choice (nonempty_atom h₁ hΓ₀)
  -- Step 1: `x ⊨ O x` over `B`.
  have hx : EntailsOn B {.atom x} (.box o (.atom x)) := by
    intro M w hBw hprem
    have hxw : M.val w x := hprem (.atom x) rfl
    have hO := hB (switchSubst x v₁ v₀) Γ (.box o ψ) h M w hBw fun γ' hγ' => by
      obtain ⟨γ, hγ, rfl⟩ := hγ'
      exact (sat_switch_pos hxw (hΓ γ hγ)).mpr (h₁ γ hγ)
    refine (sat_box_congr M o w fun u => ?_).mp hO
    by_cases hxu : M.val u x
    · exact ⟨fun _ => hxu, fun _ => (sat_switch_pos hxu hψ).mpr hψ₁⟩
    · exact ⟨fun h' => absurd ((sat_switch_neg hxu hψ).mp h') h₀, fun h' => absurd h' hxu⟩
  -- Step 2: substitute `χ` for `x`.
  intro χ M w hBw _ hχ
  apply hB (fun _ => χ) {.atom x} (.box o (.atom x)) hx M w hBw
  intro γ' hγ'
  obtain ⟨γ, hγ, rfl⟩ := hγ'
  have hγx : γ = .atom x := hγ
  subst hγx
  exact hχ

/-- **What the collapse costs.** If `B` validates "whatever is the case ought to be" and
`O φ → ¬ O ¬ φ` ("obligations do not conflict"), then at every situation in `B`, "it ought to
be that φ" is true exactly when φ is. -/
theorem collapse_ought_iff {B : Claim (situations Atom Op)}
    (hcol : ∀ χ : Formula Atom Op, EntailsOn B ∅ (.imp χ (.box o χ)))
    (hD : ∀ χ : Formula Atom Op, EntailsOn B ∅ (.imp (.box o χ) (.neg (.box o (.neg χ)))))
    {M : Model Atom Op} {w : M.W} (hBw : B ⟨M, w⟩) (χ : Formula Atom Op) :
    sat M w (.box o χ) ↔ sat M w χ := by
  have hnil : ∀ γ ∈ (∅ : Theory (Formula Atom Op)), sat M w γ :=
    fun _ h => absurd h Theory.not_mem_empty
  constructor
  · intro hO
    apply Classical.byContradiction
    intro hn
    exact hD χ M w hBw hnil hO (hcol (.neg χ) M w hBw hnil hn)
  · exact hcol χ M w hBw hnil

end Positive

/-! ## Negative oughts -/

section Negative

variable (o : Op)

/-- **The formality trilemma for negative oughts.** Suppose that over `B` a satisfiable set of
Boolean premises entails "it is not the case that it ought to be that ψ", where ψ is Boolean and
satisfiable. (This is the form of "p cannot be done, therefore it is not the case that p ought
to be done".) Then either consequence over `B` is not closed under uniform substitution, or `B`
validates "it is not the case that it ought to be that ⊤", or `B` validates `O φ → φ` for every
φ: "whatever ought to be is the case". -/
theorem formality_trilemma_negative {B : Claim (situations Atom Op)}
    {Γ : Theory (Formula Atom Op)} {ψ : Formula Atom Op}
    (hΓ : ∀ γ ∈ Γ, γ.Boolean) (hsat : ∃ v : Atom → Prop, ∀ γ ∈ Γ, eval v γ)
    (hψ : ψ.Boolean) (hψsat : ∃ v : Atom → Prop, eval v ψ)
    (h : EntailsOn B Γ (.neg (.box o ψ))) :
    ¬ SubstClosed B ∨ EntailsOn B ∅ (.neg (.box o (.neg .bot))) ∨
      ∀ χ : Formula Atom Op, EntailsOn B ∅ (.imp (.box o χ) χ) := by
  refine (Classical.em (SubstClosed B)).elim (fun hB => Or.inr ?_) (fun hB => Or.inl hB)
  by_cases hA : ∃ v : Atom → Prop, (∀ γ ∈ Γ, eval v γ) ∧ eval v ψ
  · left
    obtain ⟨v, hvΓ, hvψ⟩ := hA
    intro M w hBw _ hOtop
    apply hB (constSubst v) Γ (.neg (.box o ψ)) h M w hBw fun γ' hγ' => by
      obtain ⟨γ, hγ, rfl⟩ := hγ'
      exact (sat_constSubst_boolean (hΓ γ hγ) v M w).mpr (hvΓ γ hγ)
    exact (sat_box_congr M o w (φ := .neg .bot) (ψ := ψ.subst (constSubst v)) fun u =>
      ⟨fun _ => (sat_constSubst_boolean hψ v M u).mpr hvψ, fun _ hf => hf⟩).mp hOtop
  right
  have hent : ∀ v : Atom → Prop, (∀ γ ∈ Γ, eval v γ) → ¬ eval v ψ :=
    fun v hv hψv => hA ⟨v, hv, hψv⟩
  obtain ⟨v₁, h₁⟩ := hsat
  obtain ⟨v₀, h₀⟩ := hψsat
  have hψ₁ : ¬ eval v₁ ψ := hent v₁ h₁
  have hΓ₀ : ¬ ∀ γ ∈ Γ, eval v₀ γ := fun hall => hent v₀ hall h₀
  have x : Atom := Classical.choice (nonempty_atom h₁ hΓ₀)
  -- Step 1: `x ⊨ ¬ O ¬ x` over `B`.
  have hx : EntailsOn B {.atom x} (.neg (.box o (.neg (.atom x)))) := by
    intro M w hBw hprem hOnx
    have hxw : M.val w x := hprem (.atom x) rfl
    apply hB (switchSubst x v₁ v₀) Γ (.neg (.box o ψ)) h M w hBw fun γ' hγ' => by
      obtain ⟨γ, hγ, rfl⟩ := hγ'
      exact (sat_switch_pos hxw (hΓ γ hγ)).mpr (h₁ γ hγ)
    refine (sat_box_congr M o w fun u => ?_).mp hOnx
    by_cases hxu : M.val u x
    · exact ⟨fun h' => absurd hxu h', fun h' => absurd ((sat_switch_pos hxu hψ).mp h') hψ₁⟩
    · exact ⟨fun _ => (sat_switch_neg hxu hψ).mpr h₀, fun _ => hxu⟩
  -- Step 2: substitute `¬ χ` for `x`.
  intro χ M w hBw _ hOχ
  apply Classical.byContradiction
  intro hnχ
  apply hB (fun _ => .neg χ) {.atom x} (.neg (.box o (.neg (.atom x)))) hx M w hBw
  · intro γ' hγ'
    obtain ⟨γ, hγ, rfl⟩ := hγ'
    have hγx : γ = .atom x := hγ
    subst hγx
    exact hnχ
  · exact (sat_box_congr M o w (φ := χ) (ψ := .neg (.neg χ)) fun u =>
      ⟨fun h' hn => hn h', fun h' => Classical.byContradiction fun hn => h' hn⟩).mp hOχ

end Negative

/-! ## Every horn is inhabited -/

section Witnesses

variable (o : Op)

/-- The bridge principle "if `q`, then it ought to be that `p`", built into the situations. -/
def bridgeNarrowing (q p : Atom) : Claim (situations Atom Op) :=
  claim (.imp (.atom q) (.box o (.atom p)))

/-- A one-world model in which every atom is false and nothing is obligatory. -/
def nothingModel : Model Atom Op where
  W   := Unit
  N   := fun _ _ _ => False
  val := fun _ _ => False

/-- **Horn 1.** Building the bridge "if `q`, then it ought to be that `p`" into the situations
makes "it ought to be that `p`" follow from "`q`", and the resulting consequence is not formal.
This holds for all atoms `q` and `p`. -/
theorem bridgeNarrowing_not_formal (q p : Atom) :
    EntailsOn (bridgeNarrowing o q p) {.atom q} (.box o (.atom p)) ∧
      ¬ SubstClosed (bridgeNarrowing o q p) := by
  have hvalid : EntailsOn (bridgeNarrowing o q p) {.atom q} (.box o (.atom p)) :=
    fun _ _ hB hq => hB (hq _ rfl)
  refine ⟨hvalid, fun hB => ?_⟩
  have hin : bridgeNarrowing o q p ⟨nothingModel, ()⟩ := fun hq => hq
  have hnil : ∀ γ ∈ (∅ : Theory (Formula Atom Op)), sat (nothingModel (Op := Op)) () γ :=
    fun _ h => absurd h Theory.not_mem_empty
  rcases formality_trilemma o (ψ := .atom p) (fun γ hγ => by
      have hγq : γ = .atom q := hγ
      subst hγq
      trivial) ⟨fun _ => True, fun γ hγ => by
      have hγq : γ = .atom q := hγ
      subst hγq
      trivial⟩ trivial ⟨fun _ => False, fun h => h⟩ hvalid with h | h | h
  · exact h hB
  · exact h nothingModel () hin hnil
  · exact h (.neg .bot) nothingModel () hin hnil (fun h => h)

/-- Models in which everything is obligatory. -/
def everythingOught : Claim (situations Atom Op) := fun s => ∀ w X, s.1.N o w X

theorem everythingOught_formal : SubstClosed (everythingOught (Atom := Atom) o) :=
  substClosed_of_frameClass fun _ _ _ h => h

/-- **Horn 2.** In the models where everything is obligatory, consequence is formal, "it ought to
be that `p`" follows from "`q`", and "it ought to be that ⊥" is valid. -/
theorem everythingOught_horn (q p : Atom) :
    EntailsOn (everythingOught (Atom := Atom) o) {.atom q} (.box o (.atom p)) ∧
      EntailsOn (everythingOught (Atom := Atom) o) ∅ (.box o .bot) :=
  ⟨fun _ w hB _ => hB w _, fun _ w hB _ => hB w _⟩

/-- Models in which "it ought to be that φ" is true at a world exactly when φ is. -/
def oughtIsIs : Claim (situations Atom Op) := fun s => ∀ w X, s.1.N o w X ↔ X w

theorem oughtIsIs_formal : SubstClosed (oughtIsIs (Atom := Atom) o) :=
  substClosed_of_frameClass fun _ _ _ h => h

/-- **Horn 3.** In the models where "ought" means "is", consequence is formal, "it ought to be
that `p`" follows from "`p`", "it ought to be that ⊥" is false, and both "whatever is the case
ought to be" and "whatever ought to be is the case" are valid. -/
theorem oughtIsIs_horn (p : Atom) :
    EntailsOn (oughtIsIs (Atom := Atom) o) {.atom p} (.box o (.atom p)) ∧
      EntailsOn (oughtIsIs (Atom := Atom) o) ∅ (.neg (.box o .bot)) ∧
      (∀ χ : Formula Atom Op, EntailsOn (oughtIsIs o) ∅ (.imp χ (.box o χ))) ∧
      (∀ χ : Formula Atom Op, EntailsOn (oughtIsIs o) ∅ (.imp (.box o χ) χ)) :=
  ⟨fun _ w hB hp => (hB w _).mpr (hp _ rfl), fun _ w hB _ h => (hB w _).mp h,
    fun _ _ w hB _ hχ => (hB w _).mpr hχ, fun _ _ w hB _ hO => (hB w _).mp hO⟩

/-- Models in which nothing is obligatory. -/
def nothingOught : Claim (situations Atom Op) := fun s => ∀ w X, ¬ s.1.N o w X

theorem nothingOught_formal : SubstClosed (nothingOught (Atom := Atom) o) :=
  substClosed_of_frameClass fun _ _ _ h => h

/-- **Horn 2 for negative oughts.** In the models where nothing is obligatory, consequence is
formal, "it is not the case that it ought to be that `p`" follows from "`q`", and "it is not the
case that it ought to be that ⊤" is valid. -/
theorem nothingOught_horn (q p : Atom) :
    EntailsOn (nothingOught (Atom := Atom) o) {.atom q} (.neg (.box o (.atom p))) ∧
      EntailsOn (nothingOught (Atom := Atom) o) ∅ (.neg (.box o (.neg .bot))) :=
  ⟨fun _ w hB _ => hB w _, fun _ w hB _ => hB w _⟩

end Witnesses

end HumesLaw.Intensional
