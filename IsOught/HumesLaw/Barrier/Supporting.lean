/-
Copyright (c) 2026. Released under the MIT license.
-/
import HumesLaw.Barrier.Core

/-!
# Supporting results: necessity, and where the alternatives lead

* **Each hypothesis is needed.** For each hypothesis of the master theorem, a small concrete
  example in which a fact-to-ought "derivation" succeeds once that hypothesis is dropped:
  `factual_premises_needed`, `validity_needed`. The local form of C4 is needed too:
  `locality_needed`.
* **C4 needs C2 to be an equivalence relation.** `settled_iff_decided` can fail for a relation
  that is not one (`decided_needs_equivalence`); the relation `induced` by a class of claims
  always is one.
* **Narrowing the situations is the same as adding a premise.** `validOn_iff_valid_insert`
  and `restrict_valid_iff`. A narrowing that lets the "ought" do work cannot be purely factual
  (`narrowing_not_factual`).
* **Non-vacuity.** Some claims do work in every situation (`moral_does_work_everywhere`), so
  the master theorem is not empty.
* **Definitions and supervenience.** If a moral claim is *defined* as a factual one, or if no two
  possible situations differ only morally, nothing ever does work (`idle_of_definition`,
  `idle_of_no_moral_variation`, `idle_of_supervenient_restriction`).
* **The bins overlap** (`bins_overlap`), so the classification says "at least one", not
  "exactly one".

The concrete examples use a *two-layer* setting. A situation is a pair made of a non-moral part
and a moral part, any combination is possible, and two situations have the same facts when
their non-moral parts are equal. This is the simplest setting that respects C1's choice of
situations: every logically possible combination of facts and moral facts is a situation.
-/

namespace HumesLaw.Barrier

open HumesLaw

universe u

variable {X : Setting.{u}}

/-! ## Two-layer settings -/

/-- The *two-layer setting* over a type `F` of non-moral states and a type `N` of moral states.
Every pair is a possible situation, and two situations have the same facts iff their non-moral
parts are equal. -/
def twoLayer (F N : Type u) : Setting.{u} where
  Sit       := F × N
  sameFacts := fun s t => s.1 = t.1

section TwoLayer

variable {F N : Type u}

/-- In a two-layer setting, a claim about the non-moral part alone is purely factual. -/
theorem twoLayer_factual (P : F → Prop) :
    Factual (X := twoLayer F N) (fun s => P s.1) := by
  intro s t hst
  show P s.1 ↔ P t.1
  rw [hst]

end TwoLayer

/-- The smallest example: one yes/no non-moral fact and one yes/no moral fact. -/
abbrev toy : Setting := twoLayer Bool Bool

/-- In `toy`: "the fact holds" (e.g. "tea-drinking is common in England"). -/
def fact : Claim toy := fun s => s.1 = true

/-- In `toy`: "the moral claim holds" (e.g. "it ought to be that q"). -/
def moral : Claim toy := fun s => s.2 = true

theorem fact_factual : Factual fact := twoLayer_factual (fun b => b = true)

/-- **Non-vacuity.** The moral claim does real work in *every* situation: flipping only the
moral part flips its truth value. -/
theorem moral_does_work_everywhere (s : toy.Sit) : DoesWorkAt moral s := by
  obtain ⟨f, n⟩ := s
  refine ⟨(f, !n), rfl, ?_⟩
  cases n <;> simp [moral]

theorem moral_not_factual : ¬ Factual moral := by
  intro h
  exact not_doesWorkAt_of_factual h (true, true) (moral_does_work_everywhere _)

/-- **Non-vacuity**, in general form: there is a setting with a claim that does real work in
every situation. (`HumesLaw.Barrier.SDLInstance.ought_atom_does_work_everywhere` gives the
same for `O q` in deontic logic.) -/
theorem nonvacuous : ∃ (X : Setting.{0}) (φ : Claim X), ∀ s, DoesWorkAt φ s :=
  ⟨toy, moral, moral_does_work_everywhere⟩

/-! ## Each hypothesis of the master theorem is needed -/

/-- **(a) Factual premises are needed.** With a premise that is not purely factual, a valid
argument can have a conclusion that does real work where the premises hold. The example is
"O q, therefore O q". -/
theorem factual_premises_needed :
    ∃ (Γ : Theory (Claim toy)) (φ : Claim toy) (s : toy.Sit),
      Valid Γ φ ∧ (∀ γ ∈ Γ, γ s) ∧ DoesWorkAt φ s ∧ MoralPremise Γ := by
  refine ⟨{moral}, moral, (true, true), ?_, ?_, moral_does_work_everywhere _, ?_⟩
  · intro s hs
    exact hs moral rfl
  · intro γ hγ
    rw [Theory.mem_singleton] at hγ
    subst hγ
    rfl
  · exact ⟨moral, rfl, moral_not_factual⟩

/-- "Valid" weakened to truth-preservation *in the actual situation* only. -/
def ActuallyValid (actual : X.Sit) (Γ : Theory (Claim X)) (φ : Claim X) : Prop :=
  (∀ γ ∈ Γ, γ actual) → φ actual

/-- **(b) Real validity is needed.** If "follows" only means "true in the actual situation"
(here: the fact and the moral claim are both actually true), a purely factual premise "yields"
a moral conclusion that does real work. The argument is not valid. -/
theorem validity_needed :
    ∃ (Γ : Theory (Claim toy)) (φ : Claim toy) (actual : toy.Sit),
      ActuallyValid actual Γ φ ∧ (∀ γ ∈ Γ, Factual γ) ∧ (∀ γ ∈ Γ, γ actual) ∧
        DoesWorkAt φ actual ∧ ¬ Valid Γ φ := by
  refine ⟨{fact}, moral, (true, true), fun _ => rfl, ?_, ?_,
    moral_does_work_everywhere _, ?_⟩
  · intro γ hγ
    rw [Theory.mem_singleton] at hγ
    subst hγ
    exact fact_factual
  · intro γ hγ
    rw [Theory.mem_singleton] at hγ
    subst hγ
    rfl
  · intro hv
    have h := hv (true, false) (fun γ hγ => by
      rw [Theory.mem_singleton] at hγ
      subst hγ
      rfl)
    exact Bool.noConfusion h

/-- Prior's conclusion in the toy setting: "fact, or moral". -/
def priorClaim : Claim toy := fun s => fact s ∨ moral s

/-- **(c) Locality is needed.** The *global* version of the master theorem, "a valid argument
from purely factual premises has a conclusion that does no work *anywhere*", is false. Prior's
inference "p, therefore p ∨ O q" is valid and its premise is factual, but its conclusion does
real work in situations where `p` is false. Those situations are not ones the argument is
about, because its premise is false there. -/
theorem locality_needed :
    Valid {fact} priorClaim ∧ (∀ γ ∈ ({fact} : Theory (Claim toy)), Factual γ) ∧
      DoesWorkAt priorClaim (false, false) ∧ ¬ Factual priorClaim := by
  have hwork : DoesWorkAt priorClaim (false, false) := by
    refine ⟨(false, true), rfl, ?_⟩
    intro h
    have : priorClaim (false, false) := h.mp (Or.inr rfl)
    rcases this with h1 | h1 <;> exact Bool.noConfusion h1
  refine ⟨?_, ?_, hwork, fun h => not_doesWorkAt_of_factual h _ hwork⟩
  · intro s hs
    exact Or.inl (hs fact rfl)
  · intro γ hγ
    rw [Theory.mem_singleton] at hγ
    subst hγ
    exact fact_factual

/-- The global version of the master theorem, stated generally, is false. -/
theorem global_version_false :
    ¬ ∀ (Γ : Theory (Claim toy)) (φ : Claim toy),
        Valid Γ φ → (∀ γ ∈ Γ, Factual γ) → Factual φ := by
  intro h
  obtain ⟨hv, hf, -, hnf⟩ := locality_needed
  exact hnf (h _ _ hv hf)

/-! ## Why C2 is defined from a class of claims -/

/-- A setting whose "same facts" relation is not an equivalence relation: only `true` is related,
and only to `false`. -/
def lopsided : Setting.{0} where
  Sit       := Bool
  sameFacts := fun s t => s = true ∧ t = false

/-- **`settled_iff_decided` needs an equivalence relation.** In `lopsided`, the claim "the
situation is `true`" is settled at `false` (nothing is related to `false`), yet no purely factual
claim true at `false` logically decides it. A relation induced by a class of claims is always an
equivalence relation (`induced_equivalence`), so for C2 as defined the equivalence holds. -/
theorem decided_needs_equivalence :
    Settled (X := lopsided) (fun s => s = true) false ∧
      ¬ ∃ γ : Claim lopsided, Factual γ ∧ γ false ∧
        (Valid {γ} (fun s => s = true) ∨ Valid {γ} (fun s => ¬ s = true)) := by
  refine ⟨fun t hst => absurd hst.1 Bool.noConfusion, ?_⟩
  rintro ⟨γ, hγ, hγf, hdec | hdec⟩
  · exact Bool.noConfusion (hdec false (Theory.forall_mem_singleton.mpr hγf))
  · have hγt : γ true := (hγ true false ⟨rfl, rfl⟩).mpr hγf
    exact hdec true (Theory.forall_mem_singleton.mpr hγt) rfl

/-! ## Premises taken together versus one at a time -/

/-- "The fact holds, or the moral claim holds." -/
def factOrMoral : Claim toy := fun s => s.1 = true ∨ s.2 = true

/-- "The fact holds, or the moral claim fails." -/
def factOrNotMoral : Claim toy := fun s => s.1 = true ∨ s.2 = false

theorem allOf_pair {X : Setting.{u}} {a b : Claim X} {s : X.Sit} :
    allOf {a, b} s ↔ a s ∧ b s := by
  constructor
  · intro h
    exact ⟨h a (Or.inl rfl), h b (Or.inr rfl)⟩
  · rintro ⟨ha, hb⟩ γ (rfl | hγ)
    · exact ha
    · have hγ' : γ = b := hγ
      subst hγ'
      exact hb

/-- **Set-level factuality is strictly weaker.** Neither "p or O q" nor "p or not O q" is purely
factual, but together they say exactly "p", so they are jointly purely factual. Russell's
set-level formulation (`classification_joint`) therefore classifies more arguments correctly
than the one-premise-at-a-time `classification`: here the moral content cancels out. -/
theorem jointlyFactual_strictly_weaker :
    JointlyFactual ({factOrMoral, factOrNotMoral} : Theory (Claim toy)) ∧
      ¬ Factual factOrMoral ∧ ¬ Factual factOrNotMoral := by
  refine ⟨?_, ?_, ?_⟩
  · intro s t hst
    refine allOf_pair.trans (Iff.trans ?_ allOf_pair.symm)
    obtain ⟨f, n⟩ := s
    obtain ⟨f', n'⟩ := t
    change f = f' at hst
    subst hst
    cases f <;> cases n <;> cases n' <;> simp [factOrMoral, factOrNotMoral]
  · intro h
    have := (h (false, true) (false, false) rfl).mp (Or.inr rfl)
    simp [factOrMoral] at this
  · intro h
    have := (h (false, false) (false, true) rfl).mp (Or.inr rfl)
    simp [factOrNotMoral] at this

/-! ## The bins overlap -/

/-- The three bins are not mutually exclusive. "O q, therefore p" has a moral premise *and*
does not follow. "Therefore p" (no premises) is idle *and* does not follow. -/
theorem bins_overlap :
    (MoralPremise ({moral} : Theory (Claim toy)) ∧ DoesNotFollow {moral} fact) ∧
      (IdleOught (∅ : Theory (Claim toy)) fact ∧ DoesNotFollow ∅ fact) := by
  refine ⟨⟨⟨moral, rfl, moral_not_factual⟩, ?_⟩, ⟨?_, ?_⟩⟩
  · intro hv
    have h := hv (false, true) (fun γ hγ => by
      rw [Theory.mem_singleton] at hγ
      subst hγ
      rfl)
    exact Bool.noConfusion h
  · intro s _
    exact (factual_iff_settled_everywhere.mp fact_factual) s
  · intro hv
    exact Bool.noConfusion (hv (false, false) (fun _ h => absurd h Theory.not_mem_empty))

/-! ## Narrowing the situations is the same as adding a premise -/

/-- Validity over only the situations where `B` holds. -/
def ValidOn (B : Claim X) (Γ : Theory (Claim X)) (φ : Claim X) : Prop :=
  ∀ s : X.Sit, B s → (∀ γ ∈ Γ, γ s) → φ s

/-- **Narrowing = adding a premise.** Validity over the situations where `B` holds is the same
as validity with `B` added as a premise. -/
theorem validOn_iff_valid_insert {B : Claim X} {Γ : Theory (Claim X)} {φ : Claim X} :
    ValidOn B Γ φ ↔ Valid (insert B Γ) φ := by
  constructor
  · intro h s hs
    exact h s (hs B (Or.inl rfl)) (fun γ hγ => hs γ (Or.inr hγ))
  · intro h s hB hs
    exact h s (Theory.forall_mem_insert.mpr ⟨hB, hs⟩)

/-- The setting whose situations are only those where `B` holds, with the same "same facts"
relation. -/
def Setting.restrict (X : Setting.{u}) (B : Claim X) : Setting.{u} where
  Sit       := {s : X.Sit // B s}
  sameFacts := fun s t => X.sameFacts s.1 t.1

/-- A claim, read in the restricted setting. -/
def restrictClaim (B : Claim X) (φ : Claim X) : Claim (X.restrict B) := fun s => φ s.1

/-- **Narrowing the situations = adding a premise**, literally. An argument is valid in the
setting narrowed to `B` iff it is valid in the full setting with `B` as an extra premise. So any
principle that is built into the space of situations (supervenience, a divine-command principle,
a naturalistic identity, "ought implies can") can be moved into the premises instead. -/
theorem restrict_valid_iff {B : Claim X} {Γ : Theory (Claim X)} {φ : Claim X} :
    Valid (X := X.restrict B) (Γ.image (restrictClaim B)) (restrictClaim B φ) ↔
      Valid (insert B Γ) φ := by
  rw [← validOn_iff_valid_insert]
  constructor
  · intro h s hB hs
    exact h ⟨s, hB⟩ (Theory.forall_mem_image.mpr fun γ hγ => hs γ hγ)
  · intro h s hs
    exact h s.1 s.2 (fun γ hγ => (Theory.forall_mem_image.mp hs) γ hγ)

/-- **A narrowing that lets the "ought" do work is not purely factual.** Suppose an argument
from purely factual premises is valid over the situations where `B` holds, and its conclusion
does real work (in the full setting) in some situation where `B` and the premises hold. Then
`B` itself is not purely factual. Once moved into the premises, it is a moral premise
(Bin 1). -/
theorem narrowing_not_factual {B : Claim X} {Γ : Theory (Claim X)} {φ : Claim X}
    (hvalid : ValidOn B Γ φ) (hΓ : ∀ γ ∈ Γ, Factual γ)
    {s : X.Sit} (hB : B s) (hs : ∀ γ ∈ Γ, γ s) (hwork : DoesWorkAt φ s) :
    ¬ Factual B := by
  intro hBf
  apply no_fourth_bin (Γ := insert B Γ) (φ := φ)
  refine ⟨validOn_iff_valid_insert.mp hvalid, ?_, s, ?_, hwork⟩
  · exact Theory.forall_mem_insert.mpr ⟨hBf, hΓ⟩
  · exact Theory.forall_mem_insert.mpr ⟨hB, hs⟩

/-! ## Moral claims defined as factual ones, and supervenience -/

/-- **A defined "ought" is idle.** If a moral claim is *defined* as a purely factual claim (for
example, "wrong" defined as "causes suffering"), it never does real work. Every argument for
it is in Bin 2: its "ought" is a relabelled fact. -/
theorem idle_of_definition {moralClaim definiens : Claim X}
    (hdef : moralClaim = definiens) (hfact : Factual definiens) (s : X.Sit) :
    ¬ DoesWorkAt moralClaim s := by
  subst hdef
  exact not_doesWorkAt_of_factual hfact s

/-- If no two possible situations differ only in their moral facts, no claim ever does real
work. Every claim is then purely factual. -/
theorem idle_of_no_moral_variation
    (h : ∀ s t : X.Sit, X.sameFacts s t → s = t) (φ : Claim X) (s : X.Sit) :
    ¬ DoesWorkAt φ s := by
  rintro ⟨t, hst, hne⟩
  have := h s t hst
  subst this
  exact hne Iff.rfl

/-- **Supervenience built into the situations trivialises the question rather than answering
it.** Narrow the situations to those where `B`
holds, and let `B` make the moral facts supervene on the non-moral ones: no two `B`-situations
differ only morally. Then in the narrowed setting no claim ever does work. Every "ought" is idle,
as with an analytic definition. This is why C1 uses *logically* possible situations. -/
theorem idle_of_supervenient_restriction {B : Claim X}
    (hsup : ∀ s t : X.Sit, B s → B t → X.sameFacts s t → s = t)
    (φ : Claim (X.restrict B)) (s : (X.restrict B).Sit) : ¬ DoesWorkAt φ s := by
  apply idle_of_no_moral_variation
  intro s t hst
  exact Subtype.ext (hsup s.1 t.1 s.2 t.2 hst)

end HumesLaw.Barrier
