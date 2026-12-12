/-
Copyright (c) 2026. Released under the MIT license.
-/
import HumesLaw.Theory

/-!
# The conditions-based Hume's law (abstract core)

This file proves one theorem about *every* logic at once. It models only the ingredients that
the question whether an "ought" follows from an "is" presupposes:

* a collection of possible **situations**;
* a way of saying when two situations **agree on every non-moral fact**;
* **claims**, each treated as nothing more than "true in this situation or not".

Any sentence of any logic that has a truth-in-a-situation semantics determines a claim, so the
result covers every such logic without extra work. `HumesLaw.Barrier.SDLInstance` applies it
to the deontic logic of `HumesLaw.Core`.

Every definition carries its plain-English sentence, word for word as it appears in the
summary (`docs/summary.md`) and in the translation table (`docs/translation-table.md`). The
proofs are short, as Pigden predicted: "true but not profound". The strength of the result
lies in how hard the conditions are to deny, not in a clever proof.

## Main results

* `master_of_class`: fix *any* class of claims counted as purely factual. In a valid argument
  whose premises are in the class, the conclusion is settled by the non-moral facts in every
  situation where the premises are true. Its only inputs are the class, premises from the
  class, and validity: "same facts" (C2) is *defined* from the class (`induced`), and it is the
  largest relation under which the class is factual (`induced_largest`).
* `master`: the same for every "same facts" relation whatsoever; it is a corollary of
  `master_of_class`.
* `classification`, `classification_of_class`: every argument has a *moral premise*, has an
  *idle ought*, or *doesn't follow*. At least one applies; they can overlap
  (`HumesLaw.Barrier.bins_overlap`).
* `no_fourth_bin`: no valid argument from purely factual premises has a conclusion whose
  "ought" does real work in a situation where the premises are true.
* `repair_needs_bridge`: an invalid argument cannot be repaired into a valid one in which the
  "ought" does work unless a premise that is not purely factual is added.
* `settled_iff_decided`, `doesWorkAt_iff_undecided`: the "ought" does real work in a situation
  exactly when no purely factual truth about that situation logically decides the conclusion.
  So C4 is the is–ought question itself, asked about one situation.
* `general_barrier`: the general barrier theorem of Restall & Russell (2010), in the form "no
  fragile conclusion from satisfiable preserved premises", as a corollary.
* `master_joint`, `classification_joint`: the set-level form, in which only the premises *taken
  together* need to be factual. This follows Russell's *Barriers to Entailment* (2023), whose
  Hume's law has an "unless" clause matching Bin 2.
-/

namespace HumesLaw.Barrier

open HumesLaw

universe u

/-! ## The setting -/

/-- A *setting*: the possible situations, and when two of them agree on every non-moral fact.

**Interpretive commitment** (C1). English: “The possible situations are all the logically or
conceptually possible ones, not just the ones that some theory says are metaphysically
possible.” Hume's law is a claim about what follows *by logic alone*, so `Sit` should contain
every logically possible situation. Narrowing `Sit` is the same as adding a premise
(`HumesLaw.Barrier.restrict_valid_iff`), the added premise is not purely factual whenever it
lets an "ought" do work (`HumesLaw.Barrier.narrowing_not_factual`), and in deontic logic a
narrowing that delivers an "ought" from an "is" either is not closed under uniform substitution
or makes "ought" collapse into "is" (`HumesLaw.Barrier.Formality.formality_dilemma`). -/
structure Setting where
  /-- The possible situations. -/
  Sit       : Type u
  /-- `sameFacts s t` says that `s` and `t` agree on every non-moral fact. The theorems of this
  file hold for *every* relation: no property of it (reflexivity, symmetry, transitivity) is
  assumed. Where the relation comes from is C2: it is the relation `induced` by whatever class
  of claims is counted as purely factual. -/
  sameFacts : Sit → Sit → Prop

/-- A *claim* is identified with the situations in which it is true. -/
abbrev Claim (X : Setting.{u}) : Type u := X.Sit → Prop

variable {X : Setting.{u}}

/-! ## The four conditions -/

/-- **C1. Validity is truth-preservation.** English: “An argument is valid if no possible
situation makes all of its premises true and its conclusion false.” (Stated positively: in
every situation where all premises are true, the conclusion is true. Classically the two
readings agree; see `valid_iff_no_counterexample`.) -/
def Valid (Γ : Theory (Claim X)) (φ : Claim X) : Prop :=
  ∀ s : X.Sit, (∀ γ ∈ Γ, γ s) → φ s

/-- **C3. Purely factual.** English: “A claim is purely factual if whether it is true depends
only on the non-moral facts.” -/
def Factual (γ : Claim X) : Prop :=
  ∀ s t : X.Sit, X.sameFacts s t → (γ s ↔ γ t)

/-- English: “In a situation, the non-moral facts settle a claim if every situation that agrees
with it on every non-moral fact gives the claim the same truth value.” -/
def Settled (φ : Claim X) (s : X.Sit) : Prop :=
  ∀ t : X.Sit, X.sameFacts s t → (φ t ↔ φ s)

/-- **C4. The "ought" does real work (locally).** English: “The "ought" in a conclusion does
real work in a situation if changing only the moral facts of that situation could change
whether the conclusion is true.” Formally: some situation with the same non-moral facts gives
the conclusion a different truth value. Equivalently (`doesWorkAt_iff_undecided`): no purely
factual claim true in the situation logically implies the conclusion or its negation. -/
def DoesWorkAt (φ : Claim X) (s : X.Sit) : Prop :=
  ∃ t : X.Sit, X.sameFacts s t ∧ ¬ (φ t ↔ φ s)

/-! ### Basic facts about the conditions -/

theorem valid_iff_no_counterexample {Γ : Theory (Claim X)} {φ : Claim X} :
    Valid Γ φ ↔ ¬ ∃ s : X.Sit, (∀ γ ∈ Γ, γ s) ∧ ¬ φ s := by
  constructor
  · rintro hv ⟨s, hs, hφ⟩
    exact hφ (hv s hs)
  · intro h s hs
    apply Classical.byContradiction
    intro hφ
    exact h ⟨s, hs, hφ⟩

/-- "Does real work" is exactly "not settled". (The direction from "not settled" to "does
work" uses classical logic.) -/
theorem doesWorkAt_iff_not_settled {φ : Claim X} {s : X.Sit} :
    DoesWorkAt φ s ↔ ¬ Settled φ s := by
  constructor
  · rintro ⟨t, hst, hne⟩ hset
    exact hne (hset t hst)
  · intro h
    apply Classical.byContradiction
    intro hno
    apply h
    intro t hst
    apply Classical.byContradiction
    intro hne
    exact hno ⟨t, hst, hne⟩

/-- A claim is purely factual exactly when the non-moral facts settle it in every situation. -/
theorem factual_iff_settled_everywhere {φ : Claim X} :
    Factual φ ↔ ∀ s : X.Sit, Settled φ s := by
  constructor
  · intro h s t hst
    exact (h s t hst).symm
  · intro h s t hst
    exact (h s t hst).symm

/-- A purely factual claim never does real work. -/
theorem not_doesWorkAt_of_factual {φ : Claim X} (h : Factual φ) (s : X.Sit) :
    ¬ DoesWorkAt φ s := by
  rintro ⟨t, hst, hne⟩
  exact hne (h s t hst).symm

/-! ## C2 is a definition: "same facts" comes from what is counted as factual

Anyone who can say "these premises are purely factual" has drawn a line: some claims are counted
as purely factual. That line alone determines when two situations "agree on every non-moral
fact": they agree on every claim counted as purely factual. So C2 needs no separate assumption.
Wherever the line is drawn, the induced relation makes every claim on the factual side purely
factual (`induced_factual`), it is the largest relation that does so (`induced_largest`), and it
is an equivalence relation (`induced_equivalence`). -/

/-- **C2. Same non-moral facts.** English: “Two situations agree on every non-moral fact if
every claim counted as purely factual is true in both or false in both.”

Given a type `S` of situations and any class `F` of claims counted as purely factual, this is
the setting in which `sameFacts s t` says that `s` and `t` agree on every claim in `F`. -/
def induced (S : Type u) (F : Theory (S → Prop)) : Setting.{u} where
  Sit       := S
  sameFacts := fun s t => ∀ γ ∈ F, (γ s ↔ γ t)

/-- Every claim counted as purely factual is purely factual (C3) in the induced setting. -/
theorem induced_factual {S : Type u} {F : Theory (S → Prop)} {γ : S → Prop} (hγ : γ ∈ F) :
    Factual (X := induced S F) γ :=
  fun _ _ hst => hst γ hγ

/-- **The induced relation is the largest one.** Any relation under which every claim in `F` is
purely factual is contained in the induced relation. -/
theorem induced_largest {S : Type u} {F : Theory (S → Prop)} {R : S → S → Prop}
    (hF : ∀ γ ∈ F, Factual (X := ⟨S, R⟩) γ) {s t : S} (hst : R s t) :
    (induced S F).sameFacts s t :=
  fun γ hγ => hF γ hγ s t hst

/-- The induced relation is always an equivalence relation. -/
theorem induced_equivalence (S : Type u) (F : Theory (S → Prop)) :
    Equivalence (induced S F).sameFacts where
  refl _ _ _ := Iff.rfl
  symm h γ hγ := (h γ hγ).symm
  trans h₁ h₂ γ hγ := (h₁ γ hγ).trans (h₂ γ hγ)

/-- If every claim in `F` is purely factual in a setting `X`, then whatever the facts settle in
the setting induced by `F` they also settle in `X`. So the induced form of the master theorem
is the strongest form: it implies the form for every relation that makes the premises
factual. -/
theorem settled_of_settled_induced {F : Theory (Claim X)} (hF : ∀ γ ∈ F, Factual γ)
    {φ : Claim X} {s : X.Sit} (h : Settled (X := induced X.Sit F) φ s) : Settled φ s :=
  fun t hst => h t (induced_largest (R := X.sameFacts) hF hst)

/-- Dually, a conclusion that does real work in a setting `X` whose relation makes every claim in
`F` purely factual also does real work in the setting induced by `F`. -/
theorem doesWorkAt_induced {F : Theory (Claim X)} (hF : ∀ γ ∈ F, Factual γ)
    {φ : Claim X} {s : X.Sit} (h : DoesWorkAt φ s) : DoesWorkAt (X := induced X.Sit F) φ s :=
  match h with
  | ⟨t, hst, hne⟩ => ⟨t, induced_largest (R := X.sameFacts) hF hst, hne⟩

/-! ## The master theorem -/

/-- A variant of the master theorem with a stronger conclusion. If an argument is valid and its
premises are purely factual, then in any situation `s` where the premises are true, the
conclusion is *true* in every situation with the same non-moral facts as `s`. -/
theorem master_true {Γ : Theory (Claim X)} {φ : Claim X}
    (hvalid : Valid Γ φ) (hfactual : ∀ γ ∈ Γ, Factual γ)
    {s : X.Sit} (hs : ∀ γ ∈ Γ, γ s) :
    ∀ t : X.Sit, X.sameFacts s t → φ t := by
  intro t hst
  apply hvalid t
  intro γ hγ
  exact (hfactual γ hγ s t hst).mp (hs γ hγ)

/-- **Master theorem, from a class of factual claims.** English: “Whatever claims are counted as
purely factual, in every valid argument whose premises are all counted as purely factual, the
conclusion's "ought" does no real work in any situation where the premises are true.”

The only inputs are a class `F` of claims counted as purely factual, premises taken from `F`,
and validity (C1), which does not mention `F`. "Same facts" is the relation `induced` by `F`.

Proof: take a situation `s` where the premises hold, and any `t` that agrees with `s` on every
claim in `F`. The premises are in `F`, so they also hold at `t`. The argument is valid, so the
conclusion holds at both `s` and `t`. -/
theorem master_of_class {S : Type u} {F : Theory (S → Prop)} {Γ : Theory (S → Prop)}
    {φ : S → Prop} (hΓ : ∀ γ ∈ Γ, γ ∈ F) (hvalid : Valid (X := induced S F) Γ φ)
    {s : S} (hs : ∀ γ ∈ Γ, γ s) : Settled (X := induced S F) φ s := by
  intro t hst
  have ht : ∀ γ ∈ Γ, γ t := fun γ hγ => (hst γ (hΓ γ hγ)).mp (hs γ hγ)
  exact ⟨fun _ => hvalid s hs, fun _ => hvalid t ht⟩

/-- **Master theorem.** English: “In every valid argument whose premises are all purely
factual, the conclusion's "ought" does no real work in any situation where the premises are
true.”

Formally: if the argument is valid (C1) and every premise is purely factual (C3), then in every
situation where the premises are true, the non-moral facts settle the conclusion (C4). This
holds for every "same facts" relation, with no assumption on it.

Proof: count the premises themselves as the purely factual claims. `master_of_class` gives the
result for the induced relation, and `settled_of_settled_induced` transfers it to any relation
that makes the premises factual. -/
theorem master {Γ : Theory (Claim X)} {φ : Claim X}
    (hvalid : Valid Γ φ) (hfactual : ∀ γ ∈ Γ, Factual γ)
    {s : X.Sit} (hs : ∀ γ ∈ Γ, γ s) : Settled φ s :=
  settled_of_settled_induced hfactual (master_of_class (F := Γ) (fun _ h => h) hvalid hs)

/-- The master theorem in "does no work" form. -/
theorem master' {Γ : Theory (Claim X)} {φ : Claim X}
    (hvalid : Valid Γ φ) (hfactual : ∀ γ ∈ Γ, Factual γ)
    {s : X.Sit} (hs : ∀ γ ∈ Γ, γ s) : ¬ DoesWorkAt φ s := by
  rintro ⟨t, hst, hne⟩
  exact hne (master hvalid hfactual hs t hst)

/-! ## The classification -/

/-- **Bin 1.** English: “Moral premise: at least one premise is not purely factual.”

The label describes the argument as written, not anyone's intent. The moral premise may be
stated in moral terms, or carried by a word that can sound factual ("murder", "cruel",
"promised"). The definition treats both alike: it checks only whether a premise is purely
factual. If a needed moral premise is left unstated, the argument as written is in Bin 3, and
`repair_needs_bridge` shows that any repair adds a premise of this kind. -/
def MoralPremise (Γ : Theory (Claim X)) : Prop :=
  ∃ γ, γ ∈ Γ ∧ ¬ Factual γ

/-- **Bin 2.** English: “Idle ought: in every situation where the premises are true, the
non-moral facts already settle whether the conclusion is true.” This includes arguments with
inconsistent premises, which are true in no situation. -/
def IdleOught (Γ : Theory (Claim X)) (φ : Claim X) : Prop :=
  ∀ s : X.Sit, (∀ γ ∈ Γ, γ s) → Settled φ s

/-- **Bin 3.** English: “Doesn't follow: the argument is not valid.” -/
def DoesNotFollow (Γ : Theory (Claim X)) (φ : Claim X) : Prop :=
  ¬ Valid Γ φ

/-- If there is no moral premise, every premise is purely factual. (Classical.) -/
theorem all_factual_of_not_moralPremise {Γ : Theory (Claim X)} (h : ¬ MoralPremise Γ) :
    ∀ γ ∈ Γ, Factual γ := by
  intro γ hγ
  apply Classical.byContradiction
  intro hnf
  exact h ⟨γ, hγ, hnf⟩

/-- **Classification theorem.** English: “Every argument is in at least one of the three bins.”

The bins are *not* mutually exclusive: an invalid argument with a moral premise is in Bins
1 and 3 (`HumesLaw.Barrier.bins_overlap`). The theorem says only that there is no fourth bin.
It uses classical logic. -/
theorem classification (Γ : Theory (Claim X)) (φ : Claim X) :
    MoralPremise Γ ∨ IdleOught Γ φ ∨ DoesNotFollow Γ φ := by
  by_cases hs : MoralPremise Γ
  · exact Or.inl hs
  · by_cases hv : Valid Γ φ
    · exact Or.inr (Or.inl fun _ hprem => master hv (all_factual_of_not_moralPremise hs) hprem)
    · exact Or.inr (Or.inr hv)

/-- **Classification, from a class of factual claims.** English: “Whatever claims are counted
as purely factual, every argument has a premise not counted as purely factual, has an idle
ought, or does not follow.”

The only inputs are the class `F`, the premises and the conclusion. Bins 2 and 3 are taken in
the setting `induced` by `F`. -/
theorem classification_of_class {S : Type u} (F : Theory (S → Prop)) (Γ : Theory (S → Prop))
    (φ : S → Prop) :
    (∃ γ, γ ∈ Γ ∧ γ ∉ F) ∨ IdleOught (X := induced S F) Γ φ ∨
      DoesNotFollow (X := induced S F) Γ φ := by
  by_cases h : ∃ γ, γ ∈ Γ ∧ γ ∉ F
  · exact Or.inl h
  · have hΓ : ∀ γ ∈ Γ, γ ∈ F := fun γ hγ =>
      Classical.byContradiction fun hn => h ⟨γ, hγ, hn⟩
    by_cases hv : Valid (X := induced S F) Γ φ
    · exact Or.inr (Or.inl fun _ hs => master_of_class hΓ hv hs)
    · exact Or.inr (Or.inr hv)

/-- **The empty fourth bin.** English: “No argument is valid, has only purely factual premises,
and has a conclusion whose "ought" does real work in some situation where the premises are
true.” -/
theorem no_fourth_bin {Γ : Theory (Claim X)} {φ : Claim X} :
    ¬ (Valid Γ φ ∧ (∀ γ ∈ Γ, Factual γ) ∧
        ∃ s : X.Sit, (∀ γ ∈ Γ, γ s) ∧ DoesWorkAt φ s) := by
  rintro ⟨hvalid, hfactual, s, hs, hwork⟩
  exact master' hvalid hfactual hs hwork

/-- **Repairs need a bridge.** English: “If adding premises to an argument with purely factual
premises makes it valid, and its "ought" does real work in some situation where all the premises
are true, then one of the added premises is not purely factual.”

Formally: every premise in `Γ` is factual, adding the premises `Δ` makes the argument valid, and
the conclusion does work in some situation where all of `Γ ∪ Δ` is true. Then some added premise
in `Δ` is not purely factual. -/
theorem repair_needs_bridge {Γ Δ : Theory (Claim X)} {φ : Claim X}
    (hΓ : ∀ γ ∈ Γ, Factual γ) (hvalid : Valid (Γ ∪ Δ) φ)
    {s : X.Sit} (hs : ∀ γ ∈ Γ ∪ Δ, γ s) (hwork : DoesWorkAt φ s) :
    ∃ δ, δ ∈ Δ ∧ ¬ Factual δ := by
  apply Classical.byContradiction
  intro hno
  apply no_fourth_bin (Γ := Γ ∪ Δ) (φ := φ)
  refine ⟨hvalid, ?_, s, hs, hwork⟩
  intro γ hγ
  rcases hγ with hγ | hγ
  · exact hΓ γ hγ
  · apply Classical.byContradiction
    intro hnf
    exact hno ⟨γ, hγ, hnf⟩

/-! ## C4 is the is–ought question itself

"Does real work" (C4) is defined by varying the moral facts. The next two theorems show that it
coincides with the question Hume asked, put about a single situation: whether any purely factual
truth about that situation logically settles the conclusion. They need "same facts" to be an
equivalence relation, which it always is when it is induced by a class of claims counted as
purely factual (`induced_equivalence`). -/

/-- **Settled means logically decided by a factual truth.** English: “The non-moral facts settle
a claim in a situation exactly when some purely factual claim true in that situation logically
implies the claim or logically implies its negation.”

For "only if", the deciding claim is the complete factual description of `s`: "agrees with `s`
on every non-moral fact". -/
theorem settled_iff_decided (heq : Equivalence X.sameFacts) {φ : Claim X} {s : X.Sit} :
    Settled φ s ↔ ∃ γ : Claim X, Factual γ ∧ γ s ∧
      (Valid {γ} φ ∨ Valid {γ} (fun t => ¬ φ t)) := by
  constructor
  · intro hset
    refine ⟨fun t => X.sameFacts s t, ?_, heq.refl s, ?_⟩
    · intro t u htu
      exact ⟨fun hst => heq.trans hst htu, fun hsu => heq.trans hsu (heq.symm htu)⟩
    · by_cases hφ : φ s
      · exact Or.inl fun t ht => (hset t (ht _ rfl)).mpr hφ
      · exact Or.inr fun t ht hφt => hφ ((hset t (ht _ rfl)).mp hφt)
  · rintro ⟨γ, hγ, hγs, hdec⟩ t hst
    have hγt : γ t := (hγ s t hst).mp hγs
    rcases hdec with hdec | hdec
    · exact ⟨fun _ => hdec s (Theory.forall_mem_singleton.mpr hγs),
        fun _ => hdec t (Theory.forall_mem_singleton.mpr hγt)⟩
    · exact ⟨fun hφt => absurd hφt (hdec t (Theory.forall_mem_singleton.mpr hγt)),
        fun hφs => absurd hφs (hdec s (Theory.forall_mem_singleton.mpr hγs))⟩

/-- **Real work means no factual truth decides the conclusion.** English: “The "ought" in a
conclusion does real work in a situation exactly when no purely factual claim true in that
situation logically implies the conclusion or its negation.” -/
theorem doesWorkAt_iff_undecided (heq : Equivalence X.sameFacts) {φ : Claim X} {s : X.Sit} :
    DoesWorkAt φ s ↔ ¬ ∃ γ : Claim X, Factual γ ∧ γ s ∧
      (Valid {γ} φ ∨ Valid {γ} (fun t => ¬ φ t)) :=
  doesWorkAt_iff_not_settled.trans (not_congr (settled_iff_decided heq))

/-! ## The premises taken together (Russell's formulation)

Russell's *Barriers to Entailment* (2023), as Pigden's review in *Notre Dame Philosophical
Reviews* (2025) summarizes it, applies "descriptive" to the premise *set* as a whole, not to
each premise. Her Hume's law has the form: if the premise set is shift-insensitive and the
conclusion shift-sensitive, then the premises do not entail the conclusion, *unless* every
shift of every model of the premises makes the conclusion true. That "unless" clause is
Bin 2: `master_joint` below and `master_true` above are its analogues. The set-level version is
strictly more general (`HumesLaw.Barrier.jointlyFactual_strictly_weaker`), so it gives a finer
Bin 1. -/

/-- The claim that every premise in `Γ` is true. -/
def allOf (Γ : Theory (Claim X)) : Claim X := fun s => ∀ γ ∈ Γ, γ s

/-- The premises, *taken together*, are purely factual: whether they are all true depends only
on the non-moral facts. -/
def JointlyFactual (Γ : Theory (Claim X)) : Prop := Factual (allOf Γ)

/-- If each premise is purely factual, so are the premises taken together. -/
theorem jointlyFactual_of_factual {Γ : Theory (Claim X)} (h : ∀ γ ∈ Γ, Factual γ) :
    JointlyFactual Γ := by
  intro s t hst
  constructor
  · intro hs γ hγ
    exact (h γ hγ s t hst).mp (hs γ hγ)
  · intro ht γ hγ
    exact (h γ hγ s t hst).mpr (ht γ hγ)

/-- **Master theorem, set-level form.** If the argument is valid and its premises taken
together are purely factual, then the conclusion is *true* in every situation with the same
non-moral facts as a situation where the premises hold. (Compare Russell's "unless" clause.) -/
theorem master_joint {Γ : Theory (Claim X)} {φ : Claim X}
    (hvalid : Valid Γ φ) (hjoint : JointlyFactual Γ)
    {s : X.Sit} (hs : ∀ γ ∈ Γ, γ s) : Settled φ s := by
  intro t hst
  have ht : ∀ γ ∈ Γ, γ t := (hjoint s t hst).mp hs
  exact ⟨fun _ => hvalid s hs, fun _ => hvalid t ht⟩

/-- **Classification, set-level form.** Every argument has premises that are not jointly
purely factual, or is an idle ought, or does not follow. This refines `classification`. -/
theorem classification_joint (Γ : Theory (Claim X)) (φ : Claim X) :
    ¬ JointlyFactual Γ ∨ IdleOught Γ φ ∨ DoesNotFollow Γ φ := by
  by_cases hj : JointlyFactual Γ
  · by_cases hv : Valid Γ φ
    · exact Or.inr (Or.inl fun _ hprem => master_joint hv hj hprem)
    · exact Or.inr (Or.inr hv)
  · exact Or.inl hj

/-! ## Restall & Russell's vocabulary: preservation and fragility

Restall & Russell's general barrier theorem (2010) is stated in terms of a relation between
models. A sentence is *preserved* if its truth carries along the relation. It is *fragile* if
every model is related to one where the sentence is false. With `sameFacts` as the relation,
their theorem is a corollary of the master theorem. -/

/-- *Preserved* (Restall & Russell): truth carries over to every situation with the same
non-moral facts. -/
def Preserved (γ : Claim X) : Prop :=
  ∀ s t : X.Sit, X.sameFacts s t → γ s → γ t

/-- *Fragile* (Restall & Russell): every situation has a same-facts variant where the claim is
false. This is the *global* notion of "normative" used in `HumesLaw.Core`. -/
def Fragile (φ : Claim X) : Prop :=
  ∀ s : X.Sit, ∃ t : X.Sit, X.sameFacts s t ∧ ¬ φ t

/-- Some situation makes every premise true. -/
def Satisfiable (Γ : Theory (Claim X)) : Prop :=
  ∃ s : X.Sit, ∀ γ ∈ Γ, γ s

theorem Factual.preserved {γ : Claim X} (h : Factual γ) : Preserved γ :=
  fun s t hst hs => (h s t hst).mp hs

/-- For a symmetric `sameFacts` relation, "purely factual" (C3) is exactly Restall & Russell's
"preserved". -/
theorem factual_iff_preserved (hsymm : ∀ s t : X.Sit, X.sameFacts s t → X.sameFacts t s)
    {γ : Claim X} : Factual γ ↔ Preserved γ := by
  constructor
  · exact Factual.preserved
  · intro h s t hst
    exact ⟨h s t hst, h t s (hsymm s t hst)⟩

/-- The master theorem with the weaker hypothesis that the premises are only *preserved*. -/
theorem master_of_preserved {Γ : Theory (Claim X)} {φ : Claim X}
    (hvalid : Valid Γ φ) (hpres : ∀ γ ∈ Γ, Preserved γ)
    {s : X.Sit} (hs : ∀ γ ∈ Γ, γ s) : Settled φ s := by
  intro t hst
  have ht : ∀ γ ∈ Γ, γ t := fun γ hγ => hpres γ hγ s t hst (hs γ hγ)
  exact ⟨fun _ => hvalid s hs, fun _ => hvalid t ht⟩

/-- **Restall & Russell's general barrier theorem**, as a corollary. No fragile conclusion
follows from satisfiable premises that are all preserved. -/
theorem general_barrier {Γ : Theory (Claim X)} {φ : Claim X}
    (hpres : ∀ γ ∈ Γ, Preserved γ) (hsat : Satisfiable Γ) (hfrag : Fragile φ) :
    ¬ Valid Γ φ := by
  intro hvalid
  obtain ⟨s, hs⟩ := hsat
  obtain ⟨t, hst, hnot⟩ := hfrag s
  exact hnot ((master_of_preserved hvalid hpres hs t hst).mpr (hvalid s hs))

/-- A fragile claim does real work wherever it is true. So the global notion implies the local
one at every situation where the claim holds. -/
theorem Fragile.doesWorkAt {φ : Claim X} (h : Fragile φ) {s : X.Sit} (hs : φ s) :
    DoesWorkAt φ s := by
  obtain ⟨t, hst, hnot⟩ := h s
  exact ⟨t, hst, fun hiff => hnot (hiff.mpr hs)⟩

end HumesLaw.Barrier
