/-
Copyright (c) 2026. Released under the MIT license.
-/
import HumesLaw.Core

/-!
# "Ought implies can" as a bridge principle

We add a second modality `◇` ("can": it is *possible*, or *achievable*, that φ) together with
the bridge principle

  `O φ → ◇ φ`    ("ought implies can").

Then the "factual-looking" premise `¬ ◇ φ` ("φ cannot be done") entails the "normative-looking"
conclusion `¬ O φ` ("it is not the case that φ ought to be done").

Whether this is an inference from purely factual premises to a normative conclusion depends on
what counts as the *factual layer*.

* **Naive reading (`NarrowSameFacts`).** Keep "facts" = the valuation at the point, as in
  `HumesLaw.Core`, and keep "descriptive" = "contains no `ought`". Then the literal analogue of
  `HumesLaw.humes_law` is **false** (`naive_humes_law_fails`). The reason is that the locality
  lemma breaks (`narrow_locality_fails`): `¬ ◇ φ` has no `ought` in it, but it talks about other
  worlds, so the facts at the point do not settle its truth value. On this reading `¬ ◇ φ` is
  not descriptive in the sense of locality, and the inference does not start from purely factual
  premises.

* **Wide reading (`SameFacts`).** Count what can and cannot be done as part of the facts.
  Two pointed models now have the same facts iff they agree on *every* ought-free sentence. Then
  Hume's law holds again (`humes_law`), `O q` is still normative (`ought_atom_normative`), and
  `¬ O p` becomes **mixed** (`neg_ought_atom_mixed`). Like Prior's `p ∨ O q`, its truth is
  partly settled by the facts.

Either way the barrier stands: on both readings, no conclusion that is normative relative to the chosen factual layer follows
from satisfiable premises that are factual relative to it. The bridge principle changes how
some sentences are classified.
-/

namespace HumesLaw.Bridge

/-! ## Language and models -/

/-- Formulas of deontic logic with an extra alethic or practical modality `can φ` (`◇ φ`):
"it is possible (achievable) that φ". -/
inductive Formula (Atom : Type) : Type where
  /-- An atomic, purely factual sentence. -/
  | atom  : Atom → Formula Atom
  /-- Falsum, `⊥`. -/
  | bot   : Formula Atom
  /-- Classical negation. -/
  | neg   : Formula Atom → Formula Atom
  /-- Conjunction. -/
  | and   : Formula Atom → Formula Atom → Formula Atom
  /-- Disjunction. -/
  | or    : Formula Atom → Formula Atom → Formula Atom
  /-- Material implication. -/
  | imp   : Formula Atom → Formula Atom → Formula Atom
  /-- The deontic operator `O φ`: "it ought to be the case that φ". -/
  | ought : Formula Atom → Formula Atom
  /-- The possibility operator `◇ φ`: "it can be the case that φ". -/
  | can   : Formula Atom → Formula Atom

variable {Atom : Type}

/-- Kripke models with two relations: `R` (deontic ideality) and `C` (achievable alternatives).
The field `oic` is the frame condition for "ought implies can". -/
structure Model (Atom : Type) where
  /-- The worlds. -/
  W   : Type
  /-- `R w v`: `v` is a deontically ideal alternative to `w`. -/
  R   : W → W → Prop
  /-- `C w v`: `v` is an achievable (possible) alternative to `w`. -/
  C   : W → W → Prop
  /-- `val w a`: atom `a` is true at `w`. -/
  val : W → Atom → Prop
  /-- **Ought implies can**, as a frame condition: some ideal alternative is achievable. This
  is the standard first-order correspondent of `O φ → ◇ φ` (see
  `ought_implies_can_valid`). It also implies seriality of `R` (`Model.serial`). The stronger
  condition `R ⊆ C` would also validate `□ φ → O φ` ("whatever is unavoidable ought to be"),
  which is not part of "ought implies can". -/
  oic : ∀ w, ∃ v, R w v ∧ C w v

/-- Seriality of `R` (the SDL condition) follows from `oic`. -/
theorem Model.serial (M : Model Atom) (w : M.W) : ∃ v, M.R w v :=
  match M.oic w with
  | ⟨v, hR, _⟩ => ⟨v, hR⟩

/-- Satisfaction. `O φ` quantifies over ideal alternatives, and `◇ φ` asks for an achievable
alternative where `φ` holds. -/
def sat (M : Model Atom) : M.W → Formula Atom → Prop
  | w, .atom a    => M.val w a
  | _, .bot       => False
  | w, .neg φ     => ¬ sat M w φ
  | w, .and φ ψ   => sat M w φ ∧ sat M w ψ
  | w, .or φ ψ    => sat M w φ ∨ sat M w ψ
  | w, .imp φ ψ   => sat M w φ → sat M w ψ
  | w, .ought φ   => ∀ v, M.R w v → sat M v φ
  | w, .can φ     => ∃ v, M.C w v ∧ sat M v φ

/-- Semantic consequence, as in the core file. -/
def Entails (Γ : Theory (Formula Atom)) (φ : Formula Atom) : Prop :=
  ∀ (M : Model Atom) (w : M.W), (∀ γ ∈ Γ, sat M w γ) → sat M w φ

/-- Satisfiability, as in the core file. -/
def Satisfiable (Γ : Theory (Formula Atom)) : Prop :=
  ∃ (M : Model Atom) (w : M.W), ∀ γ ∈ Γ, sat M w γ

/-- The *syntactic* analogue of `HumesLaw.Formula.Descriptive`: no `ought` occurs. Here `can`
is allowed. -/
def Formula.OughtFree : Formula Atom → Prop
  | .atom _    => True
  | .bot       => True
  | .neg φ     => φ.OughtFree
  | .and φ ψ   => φ.OughtFree ∧ ψ.OughtFree
  | .or φ ψ    => φ.OughtFree ∧ ψ.OughtFree
  | .imp φ ψ   => φ.OughtFree ∧ ψ.OughtFree
  | .ought _   => False
  | .can φ     => φ.OughtFree

/-! ## The bridge principle and the bridge inference -/

/-- **Ought implies can is valid**: `O φ → ◇ φ` holds at every pointed model. -/
theorem ought_implies_can_valid (φ : Formula Atom) (M : Model Atom) (w : M.W) :
    sat M w (.imp (.ought φ) (.can φ)) := by
  intro hO
  obtain ⟨v, hR, hC⟩ := M.oic w
  exact ⟨v, hC, hO v hR⟩

/-- **The bridge inference**: `¬ ◇ φ ⊨ ¬ O φ` ("φ cannot be done, so it is not the case that φ
ought to be done"). -/
theorem cannot_entails_not_ought (φ : Formula Atom) :
    Entails ({.neg (.can φ)} : Theory (Formula Atom)) (.neg (.ought φ)) := by
  intro M w hΓ hO
  exact hΓ (.neg (.can φ)) rfl (ought_implies_can_valid φ M w hO)

/-- The premise `¬ ◇ p` contains no `ought`. -/
theorem cannot_oughtFree (p : Atom) : (Formula.neg (.can (.atom p))).OughtFree :=
  trivial

/-- The one-world model in which every atom is false. Its world is its own ideal and achievable
alternative. -/
def allFalse : Model Atom where
  W   := Unit
  R   := fun _ _ => True
  C   := fun _ _ => True
  val := fun _ _ => False
  oic := fun _ => ⟨(), trivial, trivial⟩

/-- `¬ ◇ p` is satisfiable: in `allFalse`, `p` cannot be made true. -/
theorem cannot_satisfiable (p : Atom) :
    Satisfiable ({.neg (.can (.atom p))} : Theory (Formula Atom)) := by
  refine ⟨allFalse, (), ?_⟩
  intro γ hγ
  rw [Theory.mem_singleton] at hγ
  subst hγ
  rintro ⟨_, _, hv⟩
  exact hv

/-! ## Reading 1: facts = atoms at the point (the naive analogue fails) -/

/-- The core file's notion of same facts: the same atoms are true at the two points. -/
def NarrowSameFacts (M : Model Atom) (w : M.W) (M' : Model Atom) (w' : M'.W) : Prop :=
  M.val w = M'.val w'

/-- The core file's notion of normativity, using `NarrowSameFacts`. -/
def NarrowNormative (φ : Formula Atom) : Prop :=
  ∀ (M : Model Atom) (w : M.W),
    ∃ (M' : Model Atom) (w' : M'.W), NarrowSameFacts M w M' w' ∧ ¬ sat M' w' φ

/-- A two-world model on `Bool`. The point `true` carries `facts`. The world `false` carries
`ideal`, and it is the only ideal *and* the only achievable alternative of both worlds. -/
def twoWorldModel (facts ideal : Atom → Prop) : Model Atom where
  W   := Bool
  R   := fun _ v => v = false
  C   := fun _ v => v = false
  val := fun
    | true  => facts
    | false => ideal
  oic := fun _ => ⟨false, rfl, rfl⟩

/-- With facts = atoms at the point, `¬ O p` is normative. Keep the point's atoms, but make the
only ideal (and achievable) alternative a world where `p` is true. -/
theorem neg_ought_atom_narrowNormative (p : Atom) :
    NarrowNormative (.neg (.ought (.atom p)) : Formula Atom) := by
  intro M w
  refine ⟨twoWorldModel (M.val w) (fun _ => True), true, rfl, ?_⟩
  intro h
  apply h
  intro v hv
  subst hv
  trivial

/-- **The naive Hume's law fails in the bridge logic.** There is a satisfiable, ought-free
premise set (`{¬ ◇ p}`) that entails a conclusion (`¬ O p`) which is normative in the core
file's sense. So the core theorem cannot be carried over unchanged once "can" is added. -/
theorem naive_humes_law_fails (p : Atom) :
    ∃ (Γ : Theory (Formula Atom)) (φ : Formula Atom),
      (∀ γ ∈ Γ, γ.OughtFree) ∧ Satisfiable Γ ∧ NarrowNormative φ ∧ Entails Γ φ := by
  refine ⟨{.neg (.can (.atom p))}, .neg (.ought (.atom p)), ?_,
    cannot_satisfiable p, neg_ought_atom_narrowNormative p, cannot_entails_not_ought _⟩
  intro γ hγ
  rw [Theory.mem_singleton] at hγ
  subst hγ
  exact cannot_oughtFree p

/-- **Diagnosis: locality fails for `can`.** `¬ ◇ p` contains no `ought`, yet two pointed
models with the same atoms at the point disagree about it. "Ought-free" no longer means
"settled by the facts at the point". This is the step of the core proof (`HumesLaw.locality`)
that breaks. -/
theorem narrow_locality_fails (p : Atom) :
    ∃ (M : Model Atom) (w : M.W) (M' : Model Atom) (w' : M'.W),
      NarrowSameFacts M w M' w' ∧
        sat M w (.neg (.can (.atom p))) ∧ ¬ sat M' w' (.neg (.can (.atom p))) := by
  refine ⟨allFalse, (), twoWorldModel (fun _ => False) (fun _ => True), true, rfl, ?_, ?_⟩
  · rintro ⟨_, _, hv⟩
    exact hv
  · intro h
    exact h ⟨false, rfl, trivial⟩

/-! ## Reading 2: facts = everything ought-free sentences can say (Hume's law restored) -/

/-- Two pointed models have the *same facts* iff they agree on every ought-free sentence. This
includes the atoms at the point and also every fact about what can and cannot be done. Only
the deontic relation `R` (and whatever is reachable only through it) is left as the
normative layer. -/
def SameFacts (M : Model Atom) (w : M.W) (M' : Model Atom) (w' : M'.W) : Prop :=
  ∀ ψ : Formula Atom, ψ.OughtFree → (sat M w ψ ↔ sat M' w' ψ)

/-- Normativity (ought-fragility) relative to the wider factual layer. -/
def Normative (φ : Formula Atom) : Prop :=
  ∀ (M : Model Atom) (w : M.W),
    ∃ (M' : Model Atom) (w' : M'.W), SameFacts M w M' w' ∧ ¬ sat M' w' φ

/-- Mixed: contains `ought`, but is not normative. -/
def Mixed (φ : Formula Atom) : Prop :=
  ¬ φ.OughtFree ∧ ¬ Normative φ

/-- **Hume's law in the bridge logic.** Satisfiable ought-free premises never entail a
conclusion that is normative relative to the wider factual layer. Locality now holds by the
definition of `SameFacts`, and the proof is the same as in the core file. -/
theorem humes_law {Γ : Theory (Formula Atom)} {φ : Formula Atom}
    (hΓ : ∀ γ ∈ Γ, γ.OughtFree) (hsat : Satisfiable Γ) (hφ : Normative φ) :
    ¬ Entails Γ φ := by
  intro hent
  obtain ⟨M, w, hMw⟩ := hsat
  obtain ⟨M', w', hfacts, hnot⟩ := hφ M w
  exact hnot (hent M' w' fun γ hγ => (hfacts γ (hΓ γ hγ)).mp (hMw γ hγ))

/-- **`¬ O p` is mixed once "ought implies can" is in force.** The facts about what can be done
can settle it: wherever `p` is impossible, `¬ O p` holds under every normative layer. Compare
`HumesLaw.neg_ought_atom_normative`: without the bridge principle, the same sentence is
normative. -/
theorem neg_ought_atom_mixed (p : Atom) : Mixed (.neg (.ought (.atom p)) : Formula Atom) := by
  refine ⟨fun h => h, ?_⟩
  intro hN
  exact humes_law
    (fun γ hγ => by rw [Theory.mem_singleton] at hγ; subst hγ; exact cannot_oughtFree p)
    (cannot_satisfiable p) hN (cannot_entails_not_ought _)

/-- Add a fresh "bad" world `none` in which every atom is false. It is an ideal alternative of
every world, but it is achievable only from itself. The old worlds keep all their achievable
alternatives, so nothing ought-free changes at them (`addBadWorld_sat`). -/
def addBadWorld (M : Model Atom) : Model Atom where
  W   := Option M.W
  R   := fun x v =>
    match x, v with
    | some x, some v => M.R x v
    | _, _ => True
  C   := fun x v =>
    match x, v with
    | some x, some v => M.C x v
    | none, none => True
    | _, _ => False
  val := fun
    | some x => M.val x
    | none => fun _ => False
  oic := by
    intro x
    cases x with
    | none => exact ⟨none, trivial, trivial⟩
    | some x =>
      obtain ⟨v, hR, hC⟩ := M.oic x
      exact ⟨some v, hR, hC⟩

/-- Adding the bad world changes no ought-free truth at the old worlds. -/
theorem addBadWorld_sat (M : Model Atom) {ψ : Formula Atom} (hψ : ψ.OughtFree) (x : M.W) :
    sat (addBadWorld M) (some x) ψ ↔ sat M x ψ := by
  induction ψ generalizing x with
  | atom _ => exact Iff.rfl
  | bot => exact Iff.rfl
  | neg φ ih => exact not_congr (ih hψ x)
  | and φ ψ ihφ ihψ => exact and_congr (ihφ hψ.1 x) (ihψ hψ.2 x)
  | or φ ψ ihφ ihψ => exact or_congr (ihφ hψ.1 x) (ihψ hψ.2 x)
  | imp φ ψ ihφ ihψ => exact imp_congr (ihφ hψ.1 x) (ihψ hψ.2 x)
  | ought _ _ => exact hψ.elim
  | can φ ih =>
    constructor
    · rintro ⟨v, hC, hv⟩
      cases v with
      | none => exact hC.elim
      | some v => exact ⟨v, hC, (ih hψ v).mp hv⟩
    · rintro ⟨v, hC, hv⟩
      exact ⟨some v, hC, (ih hψ v).mpr hv⟩

/-- **Non-triviality survives.** `O q` is still normative relative to the wider factual layer.
Whatever is true and whatever can be done, the normative layer can include an (unachievable)
ideal world where `q` fails. So the restored Hume's law is not empty. -/
theorem ought_atom_normative (q : Atom) : Normative (.ought (.atom q) : Formula Atom) := by
  intro M w
  refine ⟨addBadWorld M, some w, fun ψ hψ => (addBadWorld_sat M hψ w).symm, ?_⟩
  intro h
  exact h none trivial

end HumesLaw.Bridge
