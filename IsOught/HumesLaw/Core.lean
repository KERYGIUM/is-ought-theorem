/-
Copyright (c) 2026. Released under the MIT license.
-/
import HumesLaw.Theory

/-!
# Hume's Law: no "ought" from "is"

David Hume's is–ought thesis says that no moral *ought* can be validly derived from purely
factual premises. A. N. Prior gave apparent counterexamples, such as

  premise:    `p`          ("tea-drinking is common in England")
  conclusion: `p ∨ O q`    ("... or all New Zealanders ought to be shot")

which is classically valid (∨-introduction), although its "ought" does no real work.

The modern answer, following Gerhard Schurz (*The Is–Ought Problem*, 1997) and Greg Restall &
Gillian Russell ("Barriers to Implication", 2010), is to say what a *normative*
conclusion is: one whose truth depends on the normative facts. With that definition,
Hume's law becomes a short theorem, and Prior's sentence lands in a third, *mixed* category
that is neither descriptive nor normative.

This file formalizes that account for propositional Standard Deontic Logic (SDL).

## Main results

* `HumesLaw.locality` — descriptive formulas depend only on the facts at the point.
* `HumesLaw.humes_law` — **Hume's law**: a satisfiable set of descriptive premises never
  entails a normative conclusion.
* `HumesLaw.ought_atom_normative` — non-triviality: `O q` is normative.
* `HumesLaw.prior_valid`, `HumesLaw.prior_not_descriptive`, `HumesLaw.prior_not_normative`,
  `HumesLaw.prior_mixed` — Prior's inference is valid, but its conclusion is mixed, so it is
  not a counterexample.

Further results:

* `HumesLaw.normative_iff_not_entailed` — the **converse** of Hume's law: a formula is
  normative *exactly when* no satisfiable set of descriptive premises entails it.
* `HumesLaw.descriptive_and_normative_iff` and `HumesLaw.bot_descriptive_and_normative` — an
  edge case of the definitions. Contradictions such as `⊥` are *both* descriptive and
  normative. This is harmless for Hume's law, but it means the three categories overlap at
  this one point and do not quite partition the formulas.
-/

namespace HumesLaw

/-! ## Syntax -/

/-- Formulas of propositional deontic logic over a type `Atom` of atomic sentences.

Atoms are the *factual* vocabulary: each atom is a plain statement of how things are
("tea-drinking is common in England"). The one non-factual piece of vocabulary is the deontic
operator `ought φ`, written `O φ`: "it ought to be the case that φ". -/
inductive Formula (Atom : Type) : Type where
  /-- An atomic, purely factual sentence. -/
  | atom  : Atom → Formula Atom
  /-- Falsum, `⊥`. -/
  | bot   : Formula Atom
  /-- Classical negation, `¬ φ`. -/
  | neg   : Formula Atom → Formula Atom
  /-- Conjunction, `φ ∧ ψ`. -/
  | and   : Formula Atom → Formula Atom → Formula Atom
  /-- Disjunction, `φ ∨ ψ`. -/
  | or    : Formula Atom → Formula Atom → Formula Atom
  /-- Material implication, `φ → ψ`. -/
  | imp   : Formula Atom → Formula Atom → Formula Atom
  /-- The deontic operator `O φ`: "it ought to be the case that φ". -/
  | ought : Formula Atom → Formula Atom

variable {Atom : Type}

/-! ## Semantics: Kripke models for SDL -/

/-- A Kripke model for Standard Deontic Logic.

A *pointed model* is a model `M` together with a world `w : M.W`. In this file a pointed model
is always passed as two arguments, `(M : Model Atom) (w : M.W)`.

**Universes.** Here `W : Type` (world types live in `Type 0`), so `Model Atom : Type 1`. This
causes no problems. All quantifiers over models (in `Entails`, `Satisfiable`, `Normative`)
range over the *same* class, `Model Atom`, and `Prop` is impredicative, so
`∀ M : Model Atom, …` is still a proposition. -/
structure Model (Atom : Type) where
  /-- The worlds. -/
  W      : Type
  /-- `R w v`: `v` is a *deontically ideal alternative* to `w`. It is a world where everything
  that ought to be the case at `w` is the case. -/
  R      : W → W → Prop
  /-- `val w a`: atom `a` is true at world `w`. The function `val w` is the
  *factual* make-up of the world `w`. -/
  val    : W → Atom → Prop
  /-- Seriality: every world has at least one ideal alternative. This is the frame condition
  for SDL's axiom D, `O φ → ¬ O ¬ φ` (obligations are jointly satisfiable); see
  `axiomD_valid`. -/
  serial : ∀ w, ∃ v, R w v

/-- Satisfaction: `sat M w φ` says that `φ` is true at world `w` of model `M`. The clauses for
the classical connectives are the usual ones. `O φ` is true at `w` iff `φ` is true at every
ideal alternative of `w`. -/
def sat (M : Model Atom) : M.W → Formula Atom → Prop
  | w, .atom a    => M.val w a
  | _, .bot       => False
  | w, .neg φ     => ¬ sat M w φ
  | w, .and φ ψ   => sat M w φ ∧ sat M w ψ
  | w, .or φ ψ    => sat M w φ ∨ sat M w ψ
  | w, .imp φ ψ   => sat M w φ → sat M w ψ
  | w, .ought φ   => ∀ v, M.R w v → sat M v φ

/-- Semantic consequence: `Γ ⊨ φ` iff `φ` holds at every pointed model at which all of `Γ`
holds. This is truth-preservation in every case. -/
def Entails (Γ : Theory (Formula Atom)) (φ : Formula Atom) : Prop :=
  ∀ (M : Model Atom) (w : M.W), (∀ γ ∈ Γ, sat M w γ) → sat M w φ

@[inherit_doc] scoped infix:50 " ⊨ " => Entails

/-- `Γ` is satisfiable (consistent) if some pointed model makes all of it true. -/
def Satisfiable (Γ : Theory (Formula Atom)) : Prop :=
  ∃ (M : Model Atom) (w : M.W), ∀ γ ∈ Γ, sat M w γ

/-- Sanity check that this is SDL: axiom D, `O φ → ¬ O ¬ φ`, is valid. -/
theorem axiomD_valid (φ : Formula Atom) (M : Model Atom) (w : M.W) :
    sat M w (.imp (.ought φ) (.neg (.ought (.neg φ)))) := by
  intro hO hOneg
  obtain ⟨v, hv⟩ := M.serial w
  exact hOneg v hv (hO v hv)

/-! ## Descriptive, normative and mixed formulas -/

/-- A formula is *descriptive* (purely factual) iff it contains no `ought`. It is built from
factual atoms by the classical connectives alone, so it says nothing about what ought to be. -/
def Formula.Descriptive : Formula Atom → Prop
  | .atom _    => True
  | .bot       => True
  | .neg φ     => φ.Descriptive
  | .and φ ψ   => φ.Descriptive ∧ ψ.Descriptive
  | .or φ ψ    => φ.Descriptive ∧ ψ.Descriptive
  | .imp φ ψ   => φ.Descriptive ∧ ψ.Descriptive
  | .ought _   => False

/-- Two pointed models have the *same facts* iff exactly the same atoms are true at their
points: `M.val w = M'.val w'`.

Everything else may differ: the type of worlds, the ideality relation `R`, and the
valuation at every other world. That "everything else" is the **normative layer** of a pointed
model. It fixes which worlds are ideal and what is true there, and so it fixes what ought to
be the case at the point. So `SameFacts M w M' w'` says that `(M', w')` is the same factual
situation as `(M, w)`, possibly under a different normative order. -/
def SameFacts (M : Model Atom) (w : M.W) (M' : Model Atom) (w' : M'.W) : Prop :=
  M.val w = M'.val w'

/-- A formula is *normative* (ought-fragile) iff its truth depends on the normative layer.
However the facts are, the normative layer can be rearranged so that the formula is false.

Formally: for every pointed model `(M, w)` there is a pointed model `(M', w')` with the same
facts at which `φ` is false. No assignment of facts ever *settles* that `φ` is true. -/
def Normative (φ : Formula Atom) : Prop :=
  ∀ (M : Model Atom) (w : M.W),
    ∃ (M' : Model Atom) (w' : M'.W), SameFacts M w M' w' ∧ ¬ sat M' w' φ

/-- A formula is *mixed* iff it is neither descriptive nor normative. It mentions `ought`, but
in some factual situations the facts alone already make it true. Prior's `p ∨ O q` is the
standard example (`prior_mixed`). -/
def Mixed (φ : Formula Atom) : Prop :=
  ¬ φ.Descriptive ∧ ¬ Normative φ

/-! ## Theorem 1: locality -/

/-- **Locality lemma.** The truth value of a descriptive formula depends only on the facts at
the point. Two pointed models with the same facts agree on every descriptive formula. -/
theorem locality {φ : Formula Atom} (hφ : φ.Descriptive)
    {M M' : Model Atom} {w : M.W} {w' : M'.W} (h : SameFacts M w M' w') :
    sat M w φ ↔ sat M' w' φ := by
  induction φ with
  | atom a => exact Eq.to_iff (congrFun h a)
  | bot => exact Iff.rfl
  | neg φ ih => exact not_congr (ih hφ)
  | and φ ψ ihφ ihψ => exact and_congr (ihφ hφ.1) (ihψ hφ.2)
  | or φ ψ ihφ ihψ => exact or_congr (ihφ hφ.1) (ihψ hφ.2)
  | imp φ ψ ihφ ihψ => exact imp_congr (ihφ hφ.1) (ihψ hφ.2)
  | ought _ _ => exact hφ.elim

/-! ## Theorem 2: Hume's law -/

/-- **Hume's law (no ought from is).** If every premise is descriptive, the premises are
jointly satisfiable, and the conclusion is normative, then the premises do not entail the
conclusion.

Proof: take a pointed model `(M, w)` of `Γ`. Because `φ` is normative, some `(M', w')` with the
same facts makes `φ` false. By locality, the descriptive premises still all hold at
`(M', w')`. So `(M', w')` is a counter-model to `Γ ⊨ φ`. -/
theorem humes_law {Γ : Theory (Formula Atom)} {φ : Formula Atom}
    (hΓ : ∀ γ ∈ Γ, γ.Descriptive) (hsat : Satisfiable Γ) (hφ : Normative φ) :
    ¬ (Γ ⊨ φ) := by
  intro hent
  obtain ⟨M, w, hMw⟩ := hsat
  obtain ⟨M', w', hfacts, hnot⟩ := hφ M w
  apply hnot
  apply hent M' w'
  intro γ hγ
  exact (locality (hΓ γ hγ) hfacts).mp (hMw γ hγ)

/-- The contrapositive form of Hume's law. If a satisfiable set of descriptive premises
entails `φ`, then `φ` is not normative. -/
theorem not_normative_of_entailed {Γ : Theory (Formula Atom)} {φ : Formula Atom}
    (hΓ : ∀ γ ∈ Γ, γ.Descriptive) (hsat : Satisfiable Γ) (hent : Γ ⊨ φ) :
    ¬ Normative φ :=
  fun hφ => humes_law hΓ hsat hφ hent

/-! ### The converse: normativity is exactly underivability from the facts -/

/-- The *descriptive theory* of a pointed model: every descriptive formula true there. -/
def descriptiveTheory (M : Model Atom) (w : M.W) : Theory (Formula Atom) :=
  fun γ => γ.Descriptive ∧ sat M w γ

theorem mem_descriptiveTheory {M : Model Atom} {w : M.W} {γ : Formula Atom} :
    γ ∈ descriptiveTheory M w ↔ γ.Descriptive ∧ sat M w γ := Iff.rfl

/-- Any pointed model of the descriptive theory of `(M, w)` has the same facts as `(M, w)`.
The descriptive theory contains each true atom and the negation of each false atom. -/
theorem sameFacts_of_models_descriptiveTheory {M : Model Atom} {w : M.W}
    {M' : Model Atom} {w' : M'.W} (h : ∀ γ ∈ descriptiveTheory M w, sat M' w' γ) :
    SameFacts M w M' w' := by
  funext a
  apply propext
  constructor
  · intro ha
    exact h (.atom a) (mem_descriptiveTheory.mpr ⟨trivial, ha⟩)
  · intro ha'
    apply Classical.byContradiction
    intro hna
    exact h (.neg (.atom a)) (mem_descriptiveTheory.mpr ⟨trivial, hna⟩) ha'

/-- **Converse of Hume's law.** A formula is normative *if and only if* no satisfiable set
of descriptive premises entails it.

So the fragility definition of "normative" is not arbitrary. It picks out exactly the
conclusions that no consistent body of purely factual information can deliver. The "if"
direction is `humes_law`. For "only if": if `φ` is not normative, some pointed model `(M, w)`
has every same-facts variant making `φ` true, and then the descriptive theory of `(M, w)`
entails `φ`. -/
theorem normative_iff_not_entailed (φ : Formula Atom) :
    Normative φ ↔
      ∀ Γ : Theory (Formula Atom), (∀ γ ∈ Γ, γ.Descriptive) → Satisfiable Γ → ¬ (Γ ⊨ φ) := by
  constructor
  · intro hφ Γ hΓ hsat
    exact humes_law hΓ hsat hφ
  · intro h M w
    have hΓ : ∀ γ ∈ descriptiveTheory M w, γ.Descriptive :=
      fun _ hγ => (mem_descriptiveTheory.mp hγ).1
    have hsat : Satisfiable (descriptiveTheory M w) :=
      ⟨M, w, fun _ hγ => (mem_descriptiveTheory.mp hγ).2⟩
    have hnot := h (descriptiveTheory M w) hΓ hsat
    apply Classical.byContradiction
    intro hnone
    apply hnot
    intro M' w' hM'
    apply Classical.byContradiction
    intro hφ'
    exact hnone ⟨M', w', sameFacts_of_models_descriptiveTheory hM', hφ'⟩

/-! ## Theorem 3: non-triviality -/

/-- A two-world model on `Bool`. The point `true` carries the valuation `facts`. The world
`false` is the only ideal alternative of both worlds, and carries the valuation `ideal`. It is
serial because every world can see `false`.

Choosing `facts := M.val w` gives a variant of `(M, w)` with the same facts in which
"what ought to be" is whatever `ideal` says. -/
def twoWorldModel (facts ideal : Atom → Prop) : Model Atom where
  W      := Bool
  R      := fun _ v => v = false
  val    := fun
    | true  => facts
    | false => ideal
  serial := fun _ => ⟨false, rfl⟩

theorem sameFacts_twoWorldModel (M : Model Atom) (w : M.W) (ideal : Atom → Prop) :
    SameFacts M w (twoWorldModel (M.val w) ideal) true :=
  rfl

/-- **Non-triviality.** For every atom `q`, `O q` is normative. Whatever the facts are, the
normative layer can be arranged so that `q` ought *not* to be the case. Concretely, the only
ideal alternative is a world where every atom is false. So the class of normative formulas
is not empty. -/
theorem ought_atom_normative (q : Atom) : Normative (.ought (.atom q)) := by
  intro M w
  refine ⟨twoWorldModel (M.val w) (fun _ => False), true,
    sameFacts_twoWorldModel M w _, ?_⟩
  intro h
  exact h false rfl

/-- `¬ O q` is normative too: make the only ideal alternative a world where every atom is
true. (Compare `HumesLaw.Bridge.neg_ought_atom_mixed`: once "ought implies can" is added, this
formula stops being normative.) -/
theorem neg_ought_atom_normative (q : Atom) : Normative (.neg (.ought (.atom q))) := by
  intro M w
  refine ⟨twoWorldModel (M.val w) (fun _ => True), true,
    sameFacts_twoWorldModel M w _, ?_⟩
  intro h
  apply h
  intro v hv
  subst hv
  trivial

/-! ## Theorem 4: Prior's example is valid but harmless -/

/-- Prior's conclusion `p ∨ O q` ("tea-drinking is common in England, or all New Zealanders
ought to be shot"). -/
def priorSentence (p q : Atom) : Formula Atom :=
  .or (.atom p) (.ought (.atom q))

/-- (a) Prior's inference `p ⊨ p ∨ O q` is classically valid (∨-introduction). -/
theorem prior_valid (p q : Atom) : ({.atom p} : Theory (Formula Atom)) ⊨ priorSentence p q :=
  fun _ _ h => Or.inl (h (.atom p) rfl)

/-- (b) Prior's conclusion is not descriptive, because it contains `ought`. -/
theorem prior_not_descriptive (p q : Atom) : ¬ (priorSentence p q).Descriptive :=
  fun h => h.2

/-- The one-world model in which every atom is true. Its world is its own ideal
alternative. -/
def allTrue : Model Atom where
  W      := Unit
  R      := fun _ _ => True
  val    := fun _ _ => True
  serial := fun _ => ⟨(), trivial⟩

/-- (c) Prior's conclusion is not normative. Take a pointed model where `p` is true. Every
variant with the same facts still makes `p` true, so it makes `p ∨ O q` true however the
normative layer is arranged. In that situation the facts alone settle the conclusion. -/
theorem prior_not_normative (p q : Atom) : ¬ Normative (priorSentence p q) := by
  intro h
  obtain ⟨M', w', hfacts, hnot⟩ := h allTrue ()
  apply hnot
  apply Or.inl
  show M'.val w' p
  rw [← hfacts]
  trivial

/-- A second proof of (c) that uses Hume's law itself: `{p}` is a satisfiable descriptive
theory that entails Prior's sentence, so by `not_normative_of_entailed` the sentence cannot be
normative. -/
theorem prior_not_normative' (p q : Atom) : ¬ Normative (priorSentence p q) :=
  not_normative_of_entailed
    (fun γ hγ => by rw [Theory.mem_singleton] at hγ; subst hγ; trivial)
    ⟨allTrue, (), fun γ hγ => by rw [Theory.mem_singleton] at hγ; subst hγ; trivial⟩
    (prior_valid p q)

/-- **Prior's sentence is mixed.** It is neither descriptive nor normative. Together with
`prior_valid`, this is why Prior's inference is no counterexample to `humes_law`: its
conclusion is not normative. -/
theorem prior_mixed (p q : Atom) : Mixed (priorSentence p q) :=
  ⟨prior_not_descriptive p q, prior_not_normative p q⟩

/-! ## Edge cases of the definitions -/

/-- A descriptive formula is normative exactly when it is unsatisfiable. (By locality, it
can only fail at a same-facts variant if it already fails at the original point.) -/
theorem descriptive_and_normative_iff {φ : Formula Atom} (hφ : φ.Descriptive) :
    Normative φ ↔ ∀ (M : Model Atom) (w : M.W), ¬ sat M w φ := by
  constructor
  · intro hN M w hMw
    obtain ⟨M', w', hfacts, hnot⟩ := hN M w
    exact hnot ((locality hφ hfacts).mp hMw)
  · intro hunsat M w
    exact ⟨M, w, rfl, hunsat M w⟩

/-- **`⊥` is both descriptive and normative.** The definitions let the descriptive and
normative categories overlap, exactly on the unsatisfiable descriptive formulas. This does not
threaten `humes_law`: a satisfiable `Γ` never entails an unsatisfiable formula. It does mean
that "descriptive / normative / mixed" covers every formula without being a strict partition.
The definitions are kept as stated, and the overlap is recorded here. -/
theorem bot_descriptive_and_normative :
    (Formula.bot : Formula Atom).Descriptive ∧ Normative (Formula.bot : Formula Atom) :=
  ⟨trivial, (descriptive_and_normative_iff (φ := .bot) trivial).mpr fun _ _ h => h⟩

/-- "Mixed" is a catch-all. It contains sentences like Prior's, whose truth the *facts* can
settle, but also *logically* valid ought-sentences such as `¬ O ⊥` (an instance of axiom D),
which no rearrangement of the normative layer can falsify. -/
theorem neg_ought_bot_mixed : Mixed (.neg (.ought .bot) : Formula Atom) := by
  refine ⟨fun h => h, ?_⟩
  intro h
  obtain ⟨M', w', -, hnot⟩ := h allTrue ()
  apply hnot
  intro hO
  obtain ⟨v, hv⟩ := M'.serial w'
  exact hO v hv

end HumesLaw
