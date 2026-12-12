/-
Copyright (c) 2026. Released under the MIT license.
-/
import HumesLaw.Barrier.Supporting

/-!
# Gallery: famous "ought from is" arguments, each placed in a bin

Every entry is stated over an **arbitrary setting** and **arbitrary claims**. A *reading* of an
argument is a choice of what its words mean, and it enters each theorem as an explicit
hypothesis: for example "the institutional ought is a purely factual claim", or "the moral ought
does real work in some situation where the premises hold". The verdicts are derived from the
general results `idle_of_factual`, `missing_bridge` and `classification`. No verdict is built into
an encoding.

Three cases recur, and every argument in every setting falls under at least one of them
(`readings_exhaustive`):

* **(A) Idle ought → Bin 2.** Wherever the premises hold, the non-moral facts settle the
  conclusion. This is so whenever the conclusion is itself purely factual (`idle_of_factual`): a
  rules-of-the-game "ought", an instrumental "should", a functional "good", an analytic
  definition.
* **(B) Working ought → Bin 3, then Bin 1.** The premises are purely factual and the conclusion's
  "ought" does real work in some situation where they hold. Then the argument does not follow,
  adding the bridge premise "whenever these premises hold, so does the conclusion" makes it
  valid, and the bridge premise is not purely factual (`working_verdict`).
* **(C) Moral premise → Bin 1.** Some premise is not purely factual.

Each entry has an **exhaustiveness** theorem, `exhaustive`: every reading of that argument, in
every setting, falls under one of its listed cases. For a valid argument, case (B) cannot arise
(`valid_exhaustive`).

Each entry ends with a small `Witness` model on `Bool`. The witnesses only show that each
reading's hypotheses can be satisfied, so that no listed case is empty. The master theorem and
the parametric verdicts depend on none of them.

| Entry | Readings and verdicts |
|---|---|
| `Prior` | every reading: 1 or 2; with a factual premise: 2 |
| `ContradictoryPremises` | every reading: 2 (vacuously) |
| `OughtImpliesCan` | principle as a premise: 3, then 1; principle as logic: 2 |
| `BlackChess` | A (instrumental "should"): 2; B (moral "should"): 3, then 1 |
| `Searle` | A (institutional ought): 2; B (moral ought): 3, then 1; C ("promised" already moral): 1 |
| `FunctionalGood` | A (functional "bad"): 2; B (moral "bad"): 3, then 1 |
| `AnalyticDefinition` | "good" defined as a factual claim: 2, and it never does work |
| `Supervenience` | as a premise: 1; built into the situations: nothing ever does work |
| `Neuroscience` | A ("wrong" defined by brain facts): 2; B (moral "wrong"): 3, then 1 |
| `DivineCommand` | A (moral ought): 3, then 1; B (analytic divine command theory): 2 |
-/

namespace HumesLaw.Barrier.Gallery

open HumesLaw HumesLaw.Barrier

universe u

/-! ## Generic shapes -/

section Shapes

variable {X : Setting.{u}}

/-- The *bridge premise* for an argument from `Γ` to `m`: "whenever all of `Γ` holds, `m`
holds". -/
def bridge (Γ : Theory (Claim X)) (m : Claim X) : Claim X :=
  fun s => (∀ γ ∈ Γ, γ s) → m s

/-- **Missing bridge.** Take purely factual premises `Γ` that hold in some situation where the
conclusion `m` does real work. Then:
* the bare argument does not follow (Bin 3);
* adding the bridge premise makes it valid;
* the bridge premise is not purely factual, so the repaired argument has a moral premise
  (Bin 1). The moral premise was unstated in the original argument. -/
theorem missing_bridge {Γ : Theory (Claim X)} {m : Claim X}
    (hΓ : ∀ γ ∈ Γ, Factual γ) {s : X.Sit} (hs : ∀ γ ∈ Γ, γ s) (hwork : DoesWorkAt m s) :
    DoesNotFollow Γ m ∧ Valid (insert (bridge Γ m) Γ) m ∧
      MoralPremise (insert (bridge Γ m) Γ) := by
  refine ⟨fun hv => master' hv hΓ hs hwork, ?_, ?_⟩
  · intro t ht
    obtain ⟨hb, hΓt⟩ := Theory.forall_mem_insert.mp ht
    exact hb hΓt
  · refine ⟨bridge Γ m, Or.inl rfl, ?_⟩
    intro hb
    obtain ⟨t, hst, hne⟩ := hwork
    have hΓt : ∀ γ ∈ Γ, γ t := fun γ hγ => (hΓ γ hγ s t hst).mp (hs γ hγ)
    by_cases hm : m s
    · -- `m` holds at `s` but fails at `t`, although the bridge carries over from `s` to `t`.
      have hbt : bridge Γ m t := (hb s t hst).mp (fun _ => hm)
      exact hne ⟨fun _ => hm, fun _ => hbt hΓt⟩
    · -- `m` fails at `s` but holds at `t`, so the bridge fails at `s` and holds at `t`.
      have hmt : m t := Classical.byContradiction fun hmt => hne ⟨fun h => absurd h hmt,
        fun h => absurd h hm⟩
      exact hm ((hb s t hst).mpr (fun _ => hmt) hs)

/-- **Idle by definition.** If the conclusion is itself purely factual, every argument for it is
an idle ought (Bin 2). -/
theorem idle_of_factual {Γ : Theory (Claim X)} {φ : Claim X} (h : Factual φ) :
    IdleOught Γ φ :=
  fun s _ => (factual_iff_settled_everywhere.mp h) s

/-- **Case (B).** The premises are purely factual, and the conclusion's "ought" does real work in
some situation where they all hold. -/
def WorkingOught (Γ : Theory (Claim X)) (φ : Claim X) : Prop :=
  (∀ γ ∈ Γ, Factual γ) ∧ ∃ s : X.Sit, (∀ γ ∈ Γ, γ s) ∧ DoesWorkAt φ s

/-- **The verdict in case (B):** the argument does not follow, the bridge premise makes it
valid, and the bridge premise is not purely factual. -/
theorem working_verdict {Γ : Theory (Claim X)} {φ : Claim X} (h : WorkingOught Γ φ) :
    DoesNotFollow Γ φ ∧ Valid (insert (bridge Γ φ) Γ) φ ∧
      MoralPremise (insert (bridge Γ φ) Γ) :=
  match h with
  | ⟨hΓ, _, hs, hw⟩ => missing_bridge hΓ hs hw

/-- **Every reading is in case (A), (B) or (C).** For every argument in every setting: some
premise is not purely factual, or the ought is idle, or the premises are purely factual and the
ought does real work where they hold. This refines `classification`, since case (B) lies inside
Bin 3 (`working_verdict`). -/
theorem readings_exhaustive (Γ : Theory (Claim X)) (φ : Claim X) :
    MoralPremise Γ ∨ IdleOught Γ φ ∨ WorkingOught Γ φ := by
  rcases classification Γ φ with h | h | -
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · by_cases hm : MoralPremise Γ
    · exact Or.inl hm
    · by_cases hi : IdleOught Γ φ
      · exact Or.inr (Or.inl hi)
      · refine Or.inr (Or.inr ⟨all_factual_of_not_moralPremise hm, ?_⟩)
        apply Classical.byContradiction
        intro hno
        apply hi
        intro s hs
        apply Classical.byContradiction
        intro hns
        exact hno ⟨s, hs, doesWorkAt_iff_not_settled.mpr hns⟩

/-- **A valid argument is in case (A) or (C).** -/
theorem valid_exhaustive {Γ : Theory (Claim X)} {φ : Claim X} (hv : Valid Γ φ) :
    MoralPremise Γ ∨ IdleOught Γ φ := by
  rcases classification Γ φ with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · exact absurd hv h

/-- The negation of a purely factual claim is purely factual. -/
theorem Factual.not {γ : Claim X} (h : Factual γ) : Factual (fun s => ¬ γ s) :=
  fun s t hst => not_congr (h s t hst)

/-- The premises of a one-premise argument are purely factual if that premise is. -/
theorem singleton_factual {γ : Claim X} (h : Factual γ) :
    ∀ δ ∈ ({γ} : Theory (Claim X)), Factual δ :=
  Theory.forall_mem_singleton.mpr h

theorem pair_factual {a b : Claim X} (ha : Factual a) (hb : Factual b) :
    ∀ δ ∈ ({a, b} : Theory (Claim X)), Factual δ :=
  Theory.forall_mem_insert.mpr ⟨ha, singleton_factual hb⟩

theorem triple_factual {a b c : Claim X} (ha : Factual a) (hb : Factual b) (hc : Factual c) :
    ∀ δ ∈ ({a, b, c} : Theory (Claim X)), Factual δ :=
  Theory.forall_mem_insert.mpr ⟨ha, pair_factual hb hc⟩

theorem singleton_holds {a : Claim X} {s : X.Sit} (ha : a s) :
    ∀ δ ∈ ({a} : Theory (Claim X)), δ s :=
  Theory.forall_mem_singleton.mpr ha

theorem pair_holds {a b : Claim X} {s : X.Sit} (ha : a s) (hb : b s) :
    ∀ δ ∈ ({a, b} : Theory (Claim X)), δ s :=
  Theory.forall_mem_insert.mpr ⟨ha, singleton_holds hb⟩

theorem triple_holds {a b c : Claim X} {s : X.Sit} (ha : a s) (hb : b s) (hc : c s) :
    ∀ δ ∈ ({a, b, c} : Theory (Claim X)), δ s :=
  Theory.forall_mem_insert.mpr ⟨ha, pair_holds hb hc⟩

end Shapes

/-! ### Witness models

A claim about the non-moral part of a two-layer situation whose moral layer is one yes/no
fact, and that moral fact itself. -/

/-- A claim about the non-moral part of a two-layer situation. -/
def factClaim {F : Type} (P : F → Prop) : Claim (twoLayer F Bool) := fun s => P s.1

/-- The single moral fact of a two-layer situation ("it ought to be that …"). -/
def moralBit (F : Type) : Claim (twoLayer F Bool) := fun s => s.2 = true

theorem factClaim_factual {F : Type} (P : F → Prop) : Factual (factClaim P) :=
  twoLayer_factual P

theorem moralBit_does_work {F : Type} (s : (twoLayer F Bool).Sit) :
    DoesWorkAt (moralBit F) s := by
  obtain ⟨f, n⟩ := s
  refine ⟨(f, !n), rfl, ?_⟩
  cases n <;> simp [moralBit]

/-! ## Prior: "p, therefore p or O q" -/

/-! **Prior's disjunction.** "Tea-drinking is common in England; therefore tea-drinking is
common in England or all New Zealanders ought to be shot."

*Readings:* `p` is the premise and `m` the moral disjunct. Nothing is assumed about `m`.

*Verdict:* the inference is valid on every reading (`valid`), so it is never in Bin 3: every
reading gives Bin 1 or Bin 2 (`exhaustive`). If the premise is purely factual, Bin 2 (`idle`),
and the conclusion's "ought" does work only where the premise is false
(`works_only_where_premise_false`). -/

namespace Prior

variable {X : Setting.{u}}

/-- Prior's conclusion: "`p`, or `m`". -/
def conclusion (p m : Claim X) : Claim X := fun s => p s ∨ m s

/-- The inference is valid in every setting, whatever `p` and `m` are. -/
theorem valid (p m : Claim X) : Valid {p} (conclusion p m) :=
  fun _ hs => Or.inl (hs p rfl)

/-- **The premise is purely factual → Bin 2.** -/
theorem idle {p : Claim X} (hp : Factual p) (m : Claim X) : IdleOught {p} (conclusion p m) :=
  fun _ hs => master (valid p m) (singleton_factual hp) hs

/-- Where the conclusion's "ought" does real work, the premise is false. -/
theorem works_only_where_premise_false {p : Claim X} (hp : Factual p) (m : Claim X)
    {s : X.Sit} (hw : DoesWorkAt (conclusion p m) s) : ¬ p s :=
  fun hps => master' (valid p m) (singleton_factual hp) (singleton_holds hps) hw

/-- **Exhaustiveness.** On every reading, Prior's inference has a moral premise or an idle
ought. -/
theorem exhaustive (p m : Claim X) : MoralPremise {p} ∨ IdleOught {p} (conclusion p m) :=
  valid_exhaustive (valid p m)

/-- **Witness.** In `toy`, the premise is purely factual and the conclusion's "ought" does real
work in some situation, so the conclusion is not itself purely factual. -/
theorem witness : Factual fact ∧ ∃ s, DoesWorkAt (conclusion fact moral) s :=
  ⟨fact_factual, _, locality_needed.2.2.1⟩

end Prior

/-! ## Contradictory premises -/

/-! **Contradictory premises.** "p; not p; therefore O q."

*Verdict:* **Bin 2, vacuously, on every reading** (`idle`). No situation makes both premises
true, so "the facts settle the conclusion wherever the premises hold" is true because there is
nowhere to check. The conclusion may do real work everywhere (`witness`); no situation where it
does is one where the premises are true. -/

namespace ContradictoryPremises

variable {X : Setting.{u}}

/-- "Not `p`." -/
def notP (p : Claim X) : Claim X := fun s => ¬ p s

theorem valid (p m : Claim X) : Valid {p, notP p} m :=
  fun _ hs => absurd (hs p (Or.inl rfl)) (hs (notP p) (Or.inr rfl))

/-- **Every reading → Bin 2.** This is also the entry's exhaustiveness theorem: it has no
hypotheses. -/
theorem idle (p m : Claim X) : IdleOught {p, notP p} m :=
  fun _ hs => absurd (hs p (Or.inl rfl)) (hs (notP p) (Or.inr rfl))

/-- **Witness.** In `toy`, both premises are purely factual and the conclusion does real work in
every situation. -/
theorem witness : Factual fact ∧ Factual (notP fact) ∧ ∀ s, DoesWorkAt moral s :=
  ⟨fact_factual, Factual.not fact_factual, moral_does_work_everywhere⟩

end ContradictoryPremises

/-! ## Ought implies can (Mavrodes-style) -/

/-! **Ought implies can.** "p cannot be done; therefore it is not the case that p ought to be
done."

*Readings:* `can` is "p can be done" and `ought` is "p ought to be done". The principle "ought
implies can" is `oic can ought`.
* **As a premise (Bin 3, then Bin 1).** If "can" is purely factual and the negative ought does
  real work in some situation where p cannot be done, the bare argument does not follow
  (`as_premise`). With the principle added it is valid in every setting (`with_oic_valid`), and
  the principle is not purely factual (`oic_not_factual`).
* **As logic (Bin 2).** If "ought implies can" is a *logical* truth, the situations that violate
  it are not logically possible. In the setting narrowed to the principle, the argument has an
  idle ought (`as_logic`). By `restrict_valid_iff`, the two readings are the same argument with the
  principle moved between the logic and the premises.

This is the same fork as `HumesLaw.Bridge` and as Mavrodes' counterexample, which motivates the
limit in Russell's 2022 barrier. -/

namespace OughtImpliesCan

variable {X : Setting.{u}}

/-- "p cannot be done." -/
def cannot (can : Claim X) : Claim X := fun s => ¬ can s

/-- "It is not the case that p ought to be done." -/
def notOught (ought : Claim X) : Claim X := fun s => ¬ ought s

/-- "Ought implies can": if p ought to be done, p can be done. -/
def oic (can ought : Claim X) : Claim X := fun s => ought s → can s

/-- With the principle as a premise, the argument is valid in every setting. -/
theorem with_oic_valid (can ought : Claim X) :
    Valid {oic can ought, cannot can} (notOught ought) :=
  fun _ hs ho => hs (cannot can) (Or.inr rfl) (hs (oic can ought) (Or.inl rfl) ho)

/-- **As a premise → Bin 3, then Bin 1.** If "can" is purely factual and the negative ought does
real work in some situation where p cannot be done, the bare argument does not follow, and any
bridge that makes it valid is not purely factual. -/
theorem as_premise {can ought : Claim X} (hcan : Factual can) {s : X.Sit} (hs : ¬ can s)
    (hw : DoesWorkAt (notOught ought) s) :
    DoesNotFollow {cannot can} (notOught ought) ∧
      Valid (insert (bridge {cannot can} (notOught ought)) {cannot can}) (notOught ought) ∧
      MoralPremise (insert (bridge {cannot can} (notOught ought)) {cannot can}) :=
  missing_bridge (singleton_factual (Factual.not hcan)) (singleton_holds hs) hw

/-- **As a premise, the principle is a moral premise.** If "can" is purely factual and the
negative ought does real work in some situation where p cannot be done and the principle holds,
then "ought implies can" is not purely factual. -/
theorem oic_not_factual {can ought : Claim X} (hcan : Factual can) {s : X.Sit}
    (hs : ¬ can s) (hoic : oic can ought s) (hw : DoesWorkAt (notOught ought) s) :
    ¬ Factual (oic can ought) :=
  narrowing_not_factual (validOn_iff_valid_insert.mpr (with_oic_valid can ought))
    (singleton_factual (Factual.not hcan)) hoic (singleton_holds hs) hw

theorem with_oic_moralPremise {can ought : Claim X} (hcan : Factual can) {s : X.Sit}
    (hs : ¬ can s) (hoic : oic can ought s) (hw : DoesWorkAt (notOught ought) s) :
    MoralPremise {oic can ought, cannot can} :=
  ⟨oic can ought, Or.inl rfl, oic_not_factual hcan hs hoic hw⟩

/-- **As logic → Bin 2.** In the setting narrowed to the situations where "ought implies can"
holds, if "can" is purely factual, the argument has an idle ought. -/
theorem as_logic {can ought : Claim X} (hcan : Factual can) :
    IdleOught (X := X.restrict (oic can ought)) {restrictClaim (oic can ought) (cannot can)}
      (restrictClaim (oic can ought) (notOught ought)) := by
  have hv : Valid (X := X.restrict (oic can ought)) {restrictClaim (oic can ought) (cannot can)}
      (restrictClaim (oic can ought) (notOught ought)) :=
    fun s hs ho => hs _ rfl (s.2 ho)
  exact fun _ hs => master hv
    (singleton_factual fun s t hst => (Factual.not hcan) s.1 t.1 hst) hs

/-- **Exhaustiveness.** Every reading of "p cannot be done, therefore it is not the case that p
ought to be done" falls under case (A), (B) or (C). -/
theorem exhaustive (can ought : Claim X) :
    MoralPremise {cannot can} ∨ IdleOught {cannot can} (notOught ought) ∨
      WorkingOught {cannot can} (notOught ought) :=
  readings_exhaustive _ _

namespace Witness

/-- In `toy`: the non-moral bit says whether p can be done. -/
def can : Claim toy := fun s => s.1 = true

/-- In `toy`: the moral bit says whether p ought to be done. -/
def ought : Claim toy := fun s => s.2 = true

/-- **Witness.** In `toy`, "can" is purely factual, and at the situation where p cannot be done
and ought not to be, the principle holds and the negative ought does real work. -/
theorem hypotheses :
    Factual can ∧ ¬ can (false, false) ∧ oic can ought (false, false) ∧
      DoesWorkAt (notOught ought) (false, false) := by
  refine ⟨twoLayer_factual (fun b => b = true), Bool.noConfusion, fun h => Bool.noConfusion h,
    (false, true), rfl, ?_⟩
  simp [notOught, ought]

end Witness

end OughtImpliesCan

/-! ## Black's chess "should" -/

/-! **Black's chess example.** Roughly: "Fischer wants to mate Botvinnik; the only way to mate
Botvinnik is to move the queen; therefore Fischer should move the queen." (After Black 1964,
paraphrased.)

*Readings:* `wantsMate` and `onlyQueen` are the premises, `should` the conclusion.
* **Reading A (instrumental "should") → Bin 2.** "Fischer should move the queen" means "moving
  the queen is the only means to what Fischer wants". That is a purely factual claim about means
  and ends, so the argument has an idle ought (`readingA`).
* **Reading B (moral "should") → Bin 3, then Bin 1.** The premises are purely factual and the
  moral "should" does real work in some situation where they hold (`readingB`). The bridge premise
  needed is "whoever wants an end and has a unique means to it morally ought to take that
  means". -/

namespace BlackChess

variable {X : Setting.{u}}

/-- **Reading A → Bin 2.** If "should" is a purely factual claim, the ought is idle. -/
theorem readingA (wantsMate onlyQueen : Claim X) {should : Claim X} (h : Factual should) :
    IdleOught {wantsMate, onlyQueen} should :=
  idle_of_factual h

/-- **Reading B → Bin 3, then Bin 1.** If the premises are purely factual and "should" does real
work in some situation where they hold, the argument does not follow, and its bridge premise is
not purely factual. -/
theorem readingB {wantsMate onlyQueen should : Claim X} (hw : Factual wantsMate)
    (ho : Factual onlyQueen) {s : X.Sit} (hws : wantsMate s) (hos : onlyQueen s)
    (hwork : DoesWorkAt should s) :
    DoesNotFollow {wantsMate, onlyQueen} should ∧
      Valid (insert (bridge {wantsMate, onlyQueen} should) {wantsMate, onlyQueen}) should ∧
      MoralPremise (insert (bridge {wantsMate, onlyQueen} should) {wantsMate, onlyQueen}) :=
  missing_bridge (pair_factual hw ho) (pair_holds hws hos) hwork

/-- **Exhaustiveness.** Every reading falls under case (A), (B) or (C). -/
theorem exhaustive (wantsMate onlyQueen should : Claim X) :
    MoralPremise {wantsMate, onlyQueen} ∨ IdleOught {wantsMate, onlyQueen} should ∨
      WorkingOught {wantsMate, onlyQueen} should :=
  readings_exhaustive _ _

namespace Witness

/-- The non-moral facts. -/
structure Facts where
  /-- Fischer wants to mate Botvinnik. -/
  wantsMate      : Bool
  /-- Moving the queen is the only way to mate Botvinnik. -/
  onlyQueenMates : Bool

abbrev S : Setting := twoLayer Facts Bool

def wantsMate : Claim S := factClaim (fun f => f.wantsMate = true)
def onlyQueenMates : Claim S := factClaim (fun f => f.onlyQueenMates = true)

/-- Reading A: the instrumental "should", defined from the means–end facts. -/
def shouldInstrumental : Claim S :=
  factClaim (fun f => f.wantsMate = true ∧ f.onlyQueenMates = true)

/-- Reading B: the moral "should". -/
def shouldMoral : Claim S := moralBit Facts

/-- **Witness for Reading A.** The instrumental "should" is purely factual, and the argument for
it is valid. -/
theorem readingA_hypotheses :
    Factual shouldInstrumental ∧ Valid {wantsMate, onlyQueenMates} shouldInstrumental :=
  ⟨factClaim_factual _, fun _ hs => ⟨hs _ (Or.inl rfl), hs _ (Or.inr rfl)⟩⟩

/-- **Witness for Reading B.** The premises are purely factual, they hold at a situation, and
the moral "should" does real work there. -/
theorem readingB_hypotheses :
    Factual wantsMate ∧ Factual onlyQueenMates ∧ wantsMate (⟨true, true⟩, true) ∧
      onlyQueenMates (⟨true, true⟩, true) ∧ DoesWorkAt shouldMoral (⟨true, true⟩, true) :=
  ⟨factClaim_factual _, factClaim_factual _, rfl, rfl, moralBit_does_work _⟩

end Witness

end BlackChess

/-! ## Searle's promise -/

/-! **Searle's promising argument** (Searle 1964): "Jones uttered the words 'I hereby promise to
pay you, Smith, five dollars'; under conditions C anyone who utters these words promises, and
conditions C obtain; therefore Jones promised to pay Smith five dollars; therefore Jones ought to
pay Smith five dollars."

*Readings:* the premises are `uttered`, `conditionsC` and `promised`; the conclusion is `ought`.
Searle's *ceteris paribus* clauses are part of conditions C. Searle's argument is a *choice
between readings*, and every reading falls under one of these cases (`exhaustive`):
* **Reading A (institutional "ought") → Bin 2.** "Jones ought to pay" means "according to the
  constitutive rules of promising, Jones is to pay" (Flew's "according to them"). It is a
  purely factual claim, so the ought is idle (`readingA`).
* **Reading B (moral "ought", institutional "promised") → Bin 3, then Bin 1.** The premises are
  purely factual, and the moral "ought" does real work in some situation where they hold
  (`readingB`). The bridge premise needed is "institutional obligations of this kind are moral
  obligations".
* **Reading C ("promised" already carries a moral obligation) → Bin 1**, an embedded moral
  premise. "Jones promised" is read so that it includes Jones's having undertaken a moral
  obligation, so it is not purely factual (`readingC`). This reading is usually associated with
  Hare's reply. -/

namespace Searle

variable {X : Setting.{u}}

/-- **Reading A → Bin 2.** If the "ought" is a purely factual claim, the ought is idle. -/
theorem readingA (uttered conditionsC promised : Claim X) {ought : Claim X} (h : Factual ought) :
    IdleOught {uttered, conditionsC, promised} ought :=
  idle_of_factual h

/-- **Reading B → Bin 3, then Bin 1.** If the three premises are purely factual and the "ought"
does real work in some situation where they hold, the argument does not follow, and its bridge
premise is not purely factual. -/
theorem readingB {uttered conditionsC promised ought : Claim X} (hu : Factual uttered)
    (hc : Factual conditionsC) (hp : Factual promised) {s : X.Sit} (hus : uttered s)
    (hcs : conditionsC s) (hps : promised s) (hwork : DoesWorkAt ought s) :
    DoesNotFollow {uttered, conditionsC, promised} ought ∧
      Valid (insert (bridge {uttered, conditionsC, promised} ought)
        {uttered, conditionsC, promised}) ought ∧
      MoralPremise (insert (bridge {uttered, conditionsC, promised} ought)
        {uttered, conditionsC, promised}) :=
  missing_bridge (triple_factual hu hc hp) (triple_holds hus hcs hps) hwork

/-- **Reading C → Bin 1.** If "promised" is not purely factual, the argument has a moral
premise. -/
theorem readingC (uttered conditionsC : Claim X) {promised : Claim X} (h : ¬ Factual promised) :
    MoralPremise {uttered, conditionsC, promised} :=
  ⟨promised, Or.inr (Or.inr rfl), h⟩

/-- **Exhaustiveness.** Every reading of Searle's argument falls under case (A), (B) or (C). -/
theorem exhaustive (uttered conditionsC promised ought : Claim X) :
    MoralPremise {uttered, conditionsC, promised} ∨
      IdleOught {uttered, conditionsC, promised} ought ∨
      WorkingOught {uttered, conditionsC, promised} ought :=
  readings_exhaustive _ _

namespace Witness

/-- The non-moral facts. -/
structure Facts where
  /-- Jones uttered "I hereby promise to pay you, Smith, five dollars". -/
  uttered     : Bool
  /-- Conditions C obtain (serious utterance, ceteris paribus clauses, and so on). -/
  conditionsC : Bool

abbrev S : Setting := twoLayer Facts Bool

def uttered : Claim S := factClaim (fun f => f.uttered = true)
def conditionsC : Claim S := factClaim (fun f => f.conditionsC = true)

/-- Readings A and B: "promised" as an institutional fact (utterance under conditions C). -/
def promisedInstitutional : Claim S :=
  factClaim (fun f => f.uttered = true ∧ f.conditionsC = true)

/-- Reading C: "promised" in a sense that includes the moral obligation. -/
def promisedThick : Claim S :=
  fun s => s.1.uttered = true ∧ s.1.conditionsC = true ∧ s.2 = true

/-- Reading A: the rules-of-the-game "ought", defined by the constitutive rule of promising. -/
def institutionalOught : Claim S :=
  factClaim (fun f => f.uttered = true ∧ f.conditionsC = true)

/-- Readings B and C: the moral "ought". -/
def moralOught : Claim S := moralBit Facts

/-- **Witness for Reading A.** The institutional "ought" is purely factual, and the argument for
it is valid. -/
theorem readingA_hypotheses :
    Factual institutionalOught ∧
      Valid {uttered, conditionsC, promisedInstitutional} institutionalOught :=
  ⟨factClaim_factual _, fun _ hs => ⟨hs _ (Or.inl rfl), hs _ (Or.inr (Or.inl rfl))⟩⟩

/-- **Witness for Reading B.** The three premises are purely factual, they hold at a situation,
and the moral "ought" does real work there. -/
theorem readingB_hypotheses :
    Factual uttered ∧ Factual conditionsC ∧ Factual promisedInstitutional ∧
      uttered (⟨true, true⟩, true) ∧ conditionsC (⟨true, true⟩, true) ∧
      promisedInstitutional (⟨true, true⟩, true) ∧ DoesWorkAt moralOught (⟨true, true⟩, true) :=
  ⟨factClaim_factual _, factClaim_factual _, factClaim_factual _, rfl, rfl, ⟨rfl, rfl⟩,
    moralBit_does_work _⟩

/-- **Witness for Reading C.** The thick "promised" is not purely factual, and with it the
argument is valid. -/
theorem readingC_hypotheses :
    ¬ Factual promisedThick ∧ Valid {uttered, conditionsC, promisedThick} moralOught := by
  refine ⟨?_, fun _ hs => (hs promisedThick (Or.inr (Or.inr rfl))).2.2⟩
  intro h
  have := (h (⟨true, true⟩, true) (⟨true, true⟩, false) rfl).mp ⟨rfl, rfl, rfl⟩
  exact Bool.noConfusion this.2.2

end Witness

end Searle

/-! ## Functional "good" -/

/-! **Functional "good"** (the attributive "good" of Geach 1956; the functional concepts of
Foot and of MacIntyre's watch and farmer). Illustrated with a knife: "This knife does not cut;
therefore it is a bad knife."

*Readings:* the premise is `doesNotCut`, the conclusion `bad`.
* **Reading A (functional "bad knife") → Bin 2.** "A bad knife" means "a knife that does not do
  what knives are for", a purely factual claim (`readingA`).
* **Reading B (moral "bad") → Bin 3, then Bin 1.** The bridge premise is "knives that do not cut
  are morally bad" (`readingB`). -/

namespace FunctionalGood

variable {X : Setting.{u}}

/-- **Reading A → Bin 2.** -/
theorem readingA (doesNotCut : Claim X) {bad : Claim X} (h : Factual bad) :
    IdleOught {doesNotCut} bad :=
  idle_of_factual h

/-- **Reading B → Bin 3, then Bin 1.** -/
theorem readingB {doesNotCut bad : Claim X} (hd : Factual doesNotCut) {s : X.Sit}
    (hs : doesNotCut s) (hwork : DoesWorkAt bad s) :
    DoesNotFollow {doesNotCut} bad ∧
      Valid (insert (bridge {doesNotCut} bad) {doesNotCut}) bad ∧
      MoralPremise (insert (bridge {doesNotCut} bad) {doesNotCut}) :=
  missing_bridge (singleton_factual hd) (singleton_holds hs) hwork

/-- **Exhaustiveness.** Every reading falls under case (A), (B) or (C). -/
theorem exhaustive (doesNotCut bad : Claim X) :
    MoralPremise {doesNotCut} ∨ IdleOught {doesNotCut} bad ∨ WorkingOught {doesNotCut} bad :=
  readings_exhaustive _ _

namespace Witness

abbrev S : Setting := twoLayer Bool Bool

/-- "This knife does not cut." -/
def doesNotCut : Claim S := factClaim (fun cuts => cuts = false)

/-- Reading A: the functional "bad knife". -/
def badKnifeFunctional : Claim S := factClaim (fun cuts => cuts = false)

/-- Reading B: "bad" in the moral sense. -/
def morallyBad : Claim S := moralBit Bool

/-- **Witness for Reading A.** -/
theorem readingA_hypotheses : Factual badKnifeFunctional ∧ Valid {doesNotCut} badKnifeFunctional :=
  ⟨factClaim_factual _, fun _ hs => hs _ rfl⟩

/-- **Witness for Reading B.** -/
theorem readingB_hypotheses :
    Factual doesNotCut ∧ doesNotCut (false, true) ∧ DoesWorkAt morallyBad (false, true) :=
  ⟨factClaim_factual _, rfl, moralBit_does_work _⟩

end Witness

end FunctionalGood

/-! ## Analytic definition -/

/-! **Analytic definition.** "This is pleasant; therefore it is good", where "good" is
*defined* as "pleasant".

*Reading:* "good" is defined to be a purely factual claim.

*Verdict:* **Bin 2**. Every argument for "good", from any premises, has
an idle ought (`idle`), and "good" never does real work anywhere (`never_works`): its "ought" is
a relabelled fact. Whether the definition is *correct* is Moore's open question, a question
about the meaning of words. Every reading falls under case (A), (B) or (C) (`exhaustive`). -/

namespace AnalyticDefinition

variable {X : Setting.{u}}

/-- With "good" defined as "pleasant", "pleasant, therefore good" is valid. -/
theorem valid {pleasant good : Claim X} (hdef : good = pleasant) : Valid {pleasant} good := by
  subst hdef
  exact fun _ hs => hs _ rfl

/-- **"Good" defined as a purely factual claim → Bin 2**, whatever the premises. -/
theorem idle (Γ : Theory (Claim X)) {good definiens : Claim X} (hdef : good = definiens)
    (hf : Factual definiens) : IdleOught Γ good := by
  subst hdef
  exact idle_of_factual hf

/-- "Good" so defined never does real work. -/
theorem never_works {good definiens : Claim X} (hdef : good = definiens)
    (hf : Factual definiens) (s : X.Sit) : ¬ DoesWorkAt good s :=
  idle_of_definition hdef hf s

/-- **Exhaustiveness.** Every reading falls under case (A), (B) or (C). -/
theorem exhaustive (pleasant good : Claim X) :
    MoralPremise {pleasant} ∨ IdleOught {pleasant} good ∨ WorkingOught {pleasant} good :=
  readings_exhaustive _ _

/-- **Witness.** In `toy`, "pleasant" (the non-moral bit) is purely factual, so "good" defined
as it satisfies the reading. -/
theorem witness : Factual fact := fact_factual

end AnalyticDefinition

/-! ## Supervenience used as a premise -/

/-! **Supervenience as a premise.** "x has natural property N; therefore x is good", relying on
a particular dependence of the moral on the natural ("whatever is N is good, and nothing else
is").

*Readings:* the premise is `fact` ("x is N"), the conclusion `good`, and the dependence principle
is `dep`.
* **As a premise → Bin 1.** If the argument is valid over the situations obeying `dep` (that is,
  with `dep` as an added premise), and `good` does real work in some situation where `dep` and
  the premise hold, then `dep` is not purely factual (`as_premise`).
* **Built into the situations → every ought is idle.** If the situations are narrowed to those
  obeying `dep`, and no two of them differ only morally, nothing does real work at all
  (`built_in`). Building supervenience into the space of situations trivialises the question
  instead of answering it. This is why C1 uses *logically* possible situations. -/

namespace Supervenience

variable {X : Setting.{u}}

/-- **As a premise → Bin 1.** -/
theorem as_premise {fact good dep : Claim X} (hf : Factual fact) (hv : ValidOn dep {fact} good)
    {s : X.Sit} (hdep : dep s) (hfs : fact s) (hwork : DoesWorkAt good s) :
    ¬ Factual dep ∧ MoralPremise (insert dep {fact}) :=
  have hnf := narrowing_not_factual hv (singleton_factual hf) hdep (singleton_holds hfs) hwork
  ⟨hnf, ⟨dep, Or.inl rfl, hnf⟩⟩

/-- **Built into the situations → nothing does real work.** -/
theorem built_in {dep : Claim X}
    (hsup : ∀ s t : X.Sit, dep s → dep t → X.sameFacts s t → s = t)
    (φ : Claim (X.restrict dep)) (s : (X.restrict dep).Sit) : ¬ DoesWorkAt φ s :=
  idle_of_supervenient_restriction hsup φ s

/-- **Exhaustiveness.** Every reading of the argument with the dependence principle as a premise
falls under case (A), (B) or (C). -/
theorem exhaustive (fact good dep : Claim X) :
    MoralPremise (insert dep {fact}) ∨ IdleOught (insert dep {fact}) good ∨
      WorkingOught (insert dep {fact}) good :=
  readings_exhaustive _ _

namespace Witness

/-- In `toy`: the moral fact is fixed by the natural fact in this particular way. -/
def dependence : Claim toy := fun s => s.2 = s.1

/-- **Witness for "as a premise".** -/
theorem as_premise_hypotheses :
    Factual fact ∧ ValidOn dependence {fact} moral ∧ dependence (true, true) ∧
      fact (true, true) ∧ DoesWorkAt moral (true, true) := by
  refine ⟨fact_factual, ?_, rfl, rfl, moral_does_work_everywhere _⟩
  intro s hdep hs
  have hf : s.1 = true := hs _ rfl
  show s.2 = true
  rw [hdep, hf]

/-- **Witness for "built in".** No two situations obeying `dependence` differ only morally. -/
theorem built_in_hypotheses :
    ∀ s t : toy.Sit, dependence s → dependence t → toy.sameFacts s t → s = t := by
  intro s t hs ht hst
  obtain ⟨f, n⟩ := s
  obtain ⟨f', n'⟩ := t
  change f = f' at hst
  change n = f at hs
  change n' = f' at ht
  subst hst
  rw [hs, ht]

end Witness

end Supervenience

/-! ## An argument from neuroscience -/

/-! **An argument from neuroscience.** "Brain region X does Y when people do Z; therefore Z is
wrong."

*Readings:* the premise is `regionDoesY`, the conclusion `zWrong`.
* **Reading A ("wrong" defined by brain facts) → Bin 2** (`readingA`).
* **Reading B (moral "wrong") → Bin 3, then Bin 1.** The bridge premise is "whenever brain region
  X does Y, Z is wrong" (`readingB`). -/

namespace Neuroscience

variable {X : Setting.{u}}

/-- **Reading A → Bin 2.** -/
theorem readingA (regionDoesY : Claim X) {zWrong : Claim X} (h : Factual zWrong) :
    IdleOught {regionDoesY} zWrong :=
  idle_of_factual h

/-- **Reading B → Bin 3, then Bin 1.** -/
theorem readingB {regionDoesY zWrong : Claim X} (hr : Factual regionDoesY) {s : X.Sit}
    (hs : regionDoesY s) (hwork : DoesWorkAt zWrong s) :
    DoesNotFollow {regionDoesY} zWrong ∧
      Valid (insert (bridge {regionDoesY} zWrong) {regionDoesY}) zWrong ∧
      MoralPremise (insert (bridge {regionDoesY} zWrong) {regionDoesY}) :=
  missing_bridge (singleton_factual hr) (singleton_holds hs) hwork

/-- **Exhaustiveness.** Every reading falls under case (A), (B) or (C). -/
theorem exhaustive (regionDoesY zWrong : Claim X) :
    MoralPremise {regionDoesY} ∨ IdleOught {regionDoesY} zWrong ∨
      WorkingOught {regionDoesY} zWrong :=
  readings_exhaustive _ _

/-- **Witness.** In `toy`, the premise is purely factual (so a "wrong" defined by brain facts
satisfies Reading A), it holds at a situation, and the moral claim does real work there
(Reading B). -/
theorem witness : Factual fact ∧ fact (true, true) ∧ DoesWorkAt moral (true, true) :=
  ⟨fact_factual, rfl, moral_does_work_everywhere _⟩

end Neuroscience

/-! ## Divine command -/

/-! **Divine command.** "God commands X; therefore you ought to do X." The result applies to
every "fact, therefore ought" argument, whatever the facts concern.

*Readings:* the premise is `godCommands`, a fact about what has been commanded; the conclusion is
`ought`.
* **Reading A (moral "ought") → Bin 3, then Bin 1.** The bridge premise is the divine-command
  principle "whatever God commands, you ought to do" (`readingA`).
* **Reading B (analytic divine command theory: "you ought to do X" *means* "God commands X") →
  Bin 2** (`readingB`). Whether the definition is correct is a
  question about meaning (compare Moore's open question). -/

namespace DivineCommand

variable {X : Setting.{u}}

/-- **Reading A → Bin 3, then Bin 1.** -/
theorem readingA {godCommands ought : Claim X} (hg : Factual godCommands) {s : X.Sit}
    (hs : godCommands s) (hwork : DoesWorkAt ought s) :
    DoesNotFollow {godCommands} ought ∧
      Valid (insert (bridge {godCommands} ought) {godCommands}) ought ∧
      MoralPremise (insert (bridge {godCommands} ought) {godCommands}) :=
  missing_bridge (singleton_factual hg) (singleton_holds hs) hwork

/-- **Reading B → Bin 2.** If "ought" is defined as "God commands", the argument is valid, the
ought is idle, and it never does real work. -/
theorem readingB {godCommands ought : Claim X} (hdef : ought = godCommands)
    (hg : Factual godCommands) :
    Valid {godCommands} ought ∧ IdleOught {godCommands} ought ∧ ∀ s, ¬ DoesWorkAt ought s :=
  ⟨AnalyticDefinition.valid hdef, AnalyticDefinition.idle _ hdef hg,
    AnalyticDefinition.never_works hdef hg⟩

/-- **Exhaustiveness.** Every reading falls under case (A), (B) or (C). -/
theorem exhaustive (godCommands ought : Claim X) :
    MoralPremise {godCommands} ∨ IdleOught {godCommands} ought ∨
      WorkingOught {godCommands} ought :=
  readings_exhaustive _ _

/-- **Witness.** In `toy`, the premise is purely factual, holds at a situation, and the moral
claim does real work there (Reading A); an "ought" defined as the premise satisfies Reading B. -/
theorem witness : Factual fact ∧ fact (true, true) ∧ DoesWorkAt moral (true, true) :=
  ⟨fact_factual, rfl, moral_does_work_everywhere _⟩

end DivineCommand

end HumesLaw.Barrier.Gallery
