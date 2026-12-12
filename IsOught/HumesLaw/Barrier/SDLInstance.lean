/-
Copyright (c) 2026. Released under the MIT license.
-/
import HumesLaw.Barrier.Supporting
import HumesLaw.Core
import HumesLaw.OughtImpliesCan

/-!
# Standard Deontic Logic as an instance of the abstract core

This file connects the abstract core (`HumesLaw.Barrier.Core`) to the deontic logic of
`HumesLaw.Core` (SDL) and `HumesLaw.OughtImpliesCan` (SDL plus "can"):

* **Situations** are pointed models `⟨M, w⟩`. They live in `Type 1`, which is why the abstract
  `Setting` is universe-polymorphic.
* **Same facts** is `SameFacts` from `HumesLaw.Core`, the *narrow* notion (same atoms at the point), or
  for the bridge logic the *wide* notion (same ought-free truths).
* **Claims** are formulas, read through truth in a model.

The direct SDL theorems are then corollaries of the abstract theory:

* `humes_law_via_barrier` re-derives `HumesLaw.humes_law`;
* `bridge_humes_law_via_barrier` re-derives `HumesLaw.Bridge.humes_law`.

The direct proofs in `HumesLaw.Core` and `HumesLaw.OughtImpliesCan` serve as independent
cross-checks.

Both same-facts relations are the ones `induced` by counting the ought-free sentences as purely
factual (`narrow_sameFacts_iff_induced`, `wide_sameFacts_iff_induced`), so C2 is a definition
here too.

Further results: `local_humes_law` is the master theorem for SDL;
`ought_atom_does_work_everywhere` gives non-vacuity in deontic logic; `prior_idle` and
`prior_does_work_somewhere` treat Prior in SDL; `settled_invariant_under_reinterpretation`
connects to Pigden's criterion; `oic_idle_wide` and `cannot_not_factual_narrow` treat
"ought implies can" under both notions of fact.
-/

namespace HumesLaw.Barrier.SDLInstance

open HumesLaw HumesLaw.Barrier

variable {Atom : Type}

/-! ## SDL with the narrow notion of fact -/

/-- SDL as a setting. The situations are pointed models, and two of them have the same facts
iff the same atoms are true at their points. -/
def narrow (Atom : Type) : Setting.{1} where
  Sit       := (M : Model Atom) × M.W
  sameFacts := fun s t => SameFacts s.1 s.2 t.1 t.2

/-- The claim expressed by an SDL formula: the pointed models where it is true. -/
def claim (φ : Formula Atom) : Claim (narrow Atom) := fun s => sat s.1 s.2 φ

/-- The premises expressed by a set of SDL formulas. -/
def premises (Γ : Theory (Formula Atom)) : Theory (Claim (narrow Atom)) :=
  Γ.image claim

theorem forall_premises {Γ : Theory (Formula Atom)} {s : (narrow Atom).Sit} :
    (∀ c ∈ premises Γ, c s) ↔ ∀ γ ∈ Γ, sat s.1 s.2 γ :=
  Theory.forall_mem_image

/-- SDL consequence is validity (C1) in this setting. -/
theorem entails_iff_valid {Γ : Theory (Formula Atom)} {φ : Formula Atom} :
    Γ ⊨ φ ↔ Valid (premises Γ) (claim φ) := by
  constructor
  · intro h s hs
    exact h s.1 s.2 (forall_premises.mp hs)
  · intro h M w hMw
    exact h ⟨M, w⟩ (forall_premises.mpr hMw)

theorem satisfiable_iff {Γ : Theory (Formula Atom)} :
    HumesLaw.Satisfiable Γ ↔ Barrier.Satisfiable (premises Γ) := by
  constructor
  · rintro ⟨M, w, h⟩
    exact ⟨⟨M, w⟩, forall_premises.mpr h⟩
  · rintro ⟨s, h⟩
    exact ⟨s.1, s.2, forall_premises.mp h⟩

/-- Descriptive (ought-free) SDL formulas express purely factual claims (C3). This is the
locality lemma. -/
theorem descriptive_factual {φ : Formula Atom} (hφ : φ.Descriptive) : Factual (claim φ) :=
  fun _ _ hst => locality hφ hst

theorem premises_factual {Γ : Theory (Formula Atom)} (hΓ : ∀ γ ∈ Γ, γ.Descriptive) :
    ∀ c ∈ premises Γ, Factual c :=
  Theory.forall_mem_image.mpr fun γ hγ => descriptive_factual (hΓ γ hγ)

/-- The claims expressed by descriptive (ought-free) formulas. -/
def descriptiveClaims : Theory (Claim (narrow Atom)) :=
  fun c => ∃ φ : Formula Atom, φ.Descriptive ∧ c = claim φ

/-- **SDL's "same facts" is induced (C2).** Two pointed models have the same atoms true at their
points iff they agree on every descriptive formula. So the narrow relation is exactly the one
`induced` by counting the ought-free sentences as the purely factual claims. -/
theorem narrow_sameFacts_iff_induced {s t : (narrow Atom).Sit} :
    (narrow Atom).sameFacts s t ↔ (induced (narrow Atom).Sit descriptiveClaims).sameFacts s t := by
  constructor
  · rintro hst c ⟨φ, hφ, rfl⟩
    exact locality hφ hst
  · intro h
    funext a
    exact propext (h (claim (.atom a)) ⟨.atom a, trivial, rfl⟩)

/-- The global notion "normative" of `HumesLaw.Core` is Restall & Russell's "fragile" in this setting. -/
theorem normative_iff_fragile {φ : Formula Atom} : Normative φ ↔ Fragile (claim φ) := by
  constructor
  · intro h s
    obtain ⟨M', w', hf, hn⟩ := h s.1 s.2
    exact ⟨⟨M', w'⟩, hf, hn⟩
  · intro h M w
    obtain ⟨t, hf, hn⟩ := h ⟨M, w⟩
    exact ⟨t.1, t.2, hf, hn⟩

/-- **`HumesLaw.humes_law`, re-derived through the abstract core.** It follows from
the general barrier theorem, which follows from the master theorem. -/
theorem humes_law_via_barrier {Γ : Theory (Formula Atom)} {φ : Formula Atom}
    (hΓ : ∀ γ ∈ Γ, γ.Descriptive) (hsat : HumesLaw.Satisfiable Γ) (hφ : Normative φ) :
    ¬ (Γ ⊨ φ) := by
  rw [entails_iff_valid]
  exact general_barrier (fun c hc => (premises_factual hΓ c hc).preserved)
    (satisfiable_iff.mp hsat) (normative_iff_fragile.mp hφ)

/-- **The master theorem for SDL (local Hume's law).** If descriptive premises entail `φ`, then
at every pointed model of the premises the facts settle `φ`: no rearrangement of the
normative layer changes its truth value there. -/
theorem local_humes_law {Γ : Theory (Formula Atom)} {φ : Formula Atom}
    (hΓ : ∀ γ ∈ Γ, γ.Descriptive) (hent : Γ ⊨ φ)
    {M : Model Atom} {w : M.W} (hMw : ∀ γ ∈ Γ, sat M w γ) :
    Settled (claim φ) ⟨M, w⟩ :=
  master (entails_iff_valid.mp hent) (premises_factual hΓ) (forall_premises.mpr hMw)

/-! ### Non-vacuity in deontic logic -/

/-- **Non-vacuity.** `O q` does real work at *every* pointed model. Keeping the facts at the
point, the normative layer can make `O q` true (all ideal worlds satisfy `q`) or false (the
only ideal world falsifies `q`). -/
theorem ought_atom_does_work_everywhere (q : Atom) (s : (narrow Atom).Sit) :
    DoesWorkAt (claim (.ought (.atom q))) s := by
  by_cases h : claim (.ought (.atom q)) s
  · refine ⟨⟨twoWorldModel (s.1.val s.2) (fun _ => False), true⟩,
      sameFacts_twoWorldModel s.1 s.2 _, ?_⟩
    intro hiff
    exact hiff.mpr h false rfl
  · refine ⟨⟨twoWorldModel (s.1.val s.2) (fun _ => True), true⟩,
      sameFacts_twoWorldModel s.1 s.2 _, ?_⟩
    intro hiff
    apply h
    apply hiff.mp
    intro v hv
    subst hv
    trivial

/-! ### Prior in SDL -/

/-- Prior's inference is an idle ought (Bin 2) in SDL. -/
theorem prior_idle (p q : Atom) :
    IdleOught (premises {.atom p}) (claim (priorSentence p q)) :=
  fun _ hs => master (entails_iff_valid.mp (prior_valid p q))
    (premises_factual (Theory.forall_mem_singleton.mpr trivial)) hs

/-- Prior's conclusion does real work somewhere: at a point where `p` is false. -/
theorem prior_does_work_somewhere (p q : Atom) :
    ∃ s : (narrow Atom).Sit, DoesWorkAt (claim (priorSentence p q)) s := by
  refine ⟨⟨twoWorldModel (fun _ => False) (fun _ => True), true⟩,
    ⟨twoWorldModel (fun _ => False) (fun _ => False), true⟩, rfl, ?_⟩
  intro hiff
  have hs : claim (priorSentence p q)
      ⟨twoWorldModel (fun _ => False) (fun _ => True), true⟩ :=
    Or.inr (fun v hv => by subst hv; trivial)
  rcases hiff.mpr hs with hp | hO
  · exact hp
  · exact hO false rfl

/-! ### Pigden-style reinterpretation of "ought" -/

/-- The model `M` with "ought" reinterpreted by a different serial ideality relation `R'`. The
worlds and all facts are unchanged. -/
def reinterpret (M : Model Atom) (R' : M.W → M.W → Prop) (hR' : ∀ w, ∃ v, R' w v) :
    Model Atom :=
  { M with R := R', serial := hR' }

/-- **Connection with Pigden's criterion.** If the facts settle `φ` at `⟨M, w⟩`, then `φ` keeps
its truth value at `w` under *every* reinterpretation of "ought" on the same worlds. This is the
semantic analogue of Pigden's test (the "ought" can be swapped out salva veritate). Unlike
Pigden, we keep "ought" inside SDL: the reinterpretations must be serial. -/
theorem settled_invariant_under_reinterpretation {φ : Formula Atom} {M : Model Atom}
    {w : M.W} (hset : Settled (claim φ) ⟨M, w⟩)
    (R' : M.W → M.W → Prop) (hR' : ∀ w, ∃ v, R' w v) :
    sat (reinterpret M R' hR') w φ ↔ sat M w φ :=
  hset ⟨reinterpret M R' hR', w⟩ rfl

/-- Hence, in any valid SDL argument from descriptive premises, the conclusion's truth at any
model of the premises survives every reinterpretation of "ought". -/
theorem entailed_invariant_under_reinterpretation {Γ : Theory (Formula Atom)}
    {φ : Formula Atom} (hΓ : ∀ γ ∈ Γ, γ.Descriptive) (hent : Γ ⊨ φ)
    {M : Model Atom} {w : M.W} (hMw : ∀ γ ∈ Γ, sat M w γ)
    (R' : M.W → M.W → Prop) (hR' : ∀ w, ∃ v, R' w v) :
    sat (reinterpret M R' hR') w φ ↔ sat M w φ :=
  settled_invariant_under_reinterpretation (local_humes_law hΓ hent hMw) R' hR'

/-! ### Schurz-style replacement, read naively -/

/-- **A caution about replacement criteria.** As Pigden's review summarizes it, Schurz's
criterion says that an "ought" occurring in the conclusion but not in the premises is
irrelevant: everything in its scope can be replaced by anything, salva validitate. Read
naively, this fails for SDL's own theorems. `¬ O ⊥` follows from no premises (axiom D), but
replacing what is in the scope of `O` by an atom gives `¬ O p`, which does not. Schurz's exact
statement must handle such cases. His criterion is not formalized here. -/
theorem scope_replacement_counterexample (p : Atom) :
    ((∅ : Theory (Formula Atom)) ⊨ .neg (.ought .bot)) ∧
      ¬ ((∅ : Theory (Formula Atom)) ⊨ .neg (.ought (.atom p))) := by
  refine ⟨?_, ?_⟩
  · intro M w _ hO
    obtain ⟨v, hv⟩ := M.serial w
    exact hO v hv
  · intro h
    exact h allTrue () (fun _ hγ => absurd hγ Theory.not_mem_empty) (fun _ _ => trivial)

/-! ## The bridge logic ("ought implies can") with the wide notion of fact -/

/-- SDL plus "can" as a setting, where the facts are everything ought-free sentences can say,
including what can and cannot be done. -/
def wide (Atom : Type) : Setting.{1} where
  Sit       := (M : Bridge.Model Atom) × M.W
  sameFacts := fun s t => Bridge.SameFacts s.1 s.2 t.1 t.2

/-- The claim expressed by a formula of the bridge logic, in the wide setting. -/
def wclaim (φ : Bridge.Formula Atom) : Claim (wide Atom) := fun s => Bridge.sat s.1 s.2 φ

def wpremises (Γ : Theory (Bridge.Formula Atom)) : Theory (Claim (wide Atom)) :=
  Γ.image wclaim

theorem forall_wpremises {Γ : Theory (Bridge.Formula Atom)} {s : (wide Atom).Sit} :
    (∀ c ∈ wpremises Γ, c s) ↔ ∀ γ ∈ Γ, Bridge.sat s.1 s.2 γ :=
  Theory.forall_mem_image

theorem bridge_entails_iff_valid {Γ : Theory (Bridge.Formula Atom)} {φ : Bridge.Formula Atom} :
    Bridge.Entails Γ φ ↔ Valid (wpremises Γ) (wclaim φ) := by
  constructor
  · intro h s hs
    exact h s.1 s.2 (forall_wpremises.mp hs)
  · intro h M w hMw
    exact h ⟨M, w⟩ (forall_wpremises.mpr hMw)

/-- The claims expressed by ought-free formulas of the bridge logic. -/
def oughtFreeClaims : Theory (Claim (wide Atom)) :=
  fun c => ∃ φ : Bridge.Formula Atom, φ.OughtFree ∧ c = wclaim φ

/-- **The wide "same facts" is induced (C2)**: it is the relation `induced` by counting every
ought-free sentence of the bridge logic, including what can and cannot be done, as purely
factual. -/
theorem wide_sameFacts_iff_induced {s t : (wide Atom).Sit} :
    (wide Atom).sameFacts s t ↔ (induced (wide Atom).Sit oughtFreeClaims).sameFacts s t := by
  constructor
  · rintro hst c ⟨φ, hφ, rfl⟩
    exact hst φ hφ
  · intro h φ hφ
    exact h (wclaim φ) ⟨φ, hφ, rfl⟩

/-- In the wide setting, every ought-free formula is purely factual, by definition. -/
theorem oughtFree_factual {φ : Bridge.Formula Atom} (hφ : φ.OughtFree) : Factual (wclaim φ) :=
  fun _ _ hst => hst φ hφ

theorem wpremises_factual {Γ : Theory (Bridge.Formula Atom)} (hΓ : ∀ γ ∈ Γ, γ.OughtFree) :
    ∀ c ∈ wpremises Γ, Factual c :=
  Theory.forall_mem_image.mpr fun γ hγ => oughtFree_factual (hΓ γ hγ)

/-- **`HumesLaw.Bridge.humes_law`, re-derived through the abstract core.** -/
theorem bridge_humes_law_via_barrier {Γ : Theory (Bridge.Formula Atom)}
    {φ : Bridge.Formula Atom}
    (hΓ : ∀ γ ∈ Γ, γ.OughtFree) (hsat : Bridge.Satisfiable Γ) (hφ : Bridge.Normative φ) :
    ¬ Bridge.Entails Γ φ := by
  rw [bridge_entails_iff_valid]
  refine general_barrier (fun c hc => (wpremises_factual hΓ c hc).preserved) ?_ ?_
  · obtain ⟨M, w, h⟩ := hsat
    exact ⟨⟨M, w⟩, forall_wpremises.mpr h⟩
  · intro s
    obtain ⟨M', w', hf, hn⟩ := hφ s.1 s.2
    exact ⟨⟨M', w'⟩, hf, hn⟩

/-- **"Ought implies can" with "can" as a fact → Bin 2.** In the wide setting, "p cannot be
done, therefore it is not the case that p ought to be done" is an idle ought. Wherever `p` is
impossible, the facts about ability settle the negative ought. -/
theorem oic_idle_wide (p : Atom) :
    IdleOught (wpremises {.neg (.can (.atom p))}) (wclaim (.neg (.ought (.atom p)))) :=
  fun _ hs => master (bridge_entails_iff_valid.mp (Bridge.cannot_entails_not_ought _))
    (wpremises_factual (Theory.forall_mem_singleton.mpr (Bridge.cannot_oughtFree p))) hs

/-! ## The bridge logic with the narrow notion of fact -/

/-- SDL plus "can" with the *narrow* notion of fact (same atoms at the point). Here what can be
done counts as part of the non-factual layer. -/
def narrowBridge (Atom : Type) : Setting.{1} where
  Sit       := (M : Bridge.Model Atom) × M.W
  sameFacts := fun s t => Bridge.NarrowSameFacts s.1 s.2 t.1 t.2

def nclaim (φ : Bridge.Formula Atom) : Claim (narrowBridge Atom) :=
  fun s => Bridge.sat s.1 s.2 φ

/-- **"Ought implies can" with narrow facts → Bin 1.** The premise "p cannot be done" is not
purely factual in this setting, so the argument has a moral premise in the technical sense: a
premise that is not purely factual. This is why the
*syntactic* Hume's law fails here (`HumesLaw.Bridge.naive_humes_law_fails`): "contains no
ought" and "purely factual" have come apart. The abstract master theorem is unaffected. It
simply classifies the argument differently, according to what is counted as fact (C2). -/
theorem cannot_not_factual_narrow (p : Atom) : ¬ Factual (nclaim (.neg (.can (.atom p)))) := by
  intro h
  obtain ⟨M, w, M', w', hf, hs, hn⟩ := Bridge.narrow_locality_fails p
  exact hn ((h ⟨M, w⟩ ⟨M', w'⟩ hf).mp hs)

theorem oic_moralPremise_narrow (p : Atom) :
    MoralPremise (Theory.image nclaim {(.neg (.can (.atom p)) : Bridge.Formula Atom)}) :=
  ⟨nclaim (.neg (.can (.atom p))), ⟨_, rfl, rfl⟩, cannot_not_factual_narrow p⟩

end HumesLaw.Barrier.SDLInstance
