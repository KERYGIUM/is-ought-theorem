# Hume's Law in Lean 4: No "Ought" from "Is"

## Abstract

Hume's is–ought thesis holds that no moral "ought" follows from purely factual premises. We
formalize the thesis in the Lean 4 proof assistant as a theorem about any logic whose sentences
are true or false in possible situations. The theorem has two hypotheses: the argument is valid,
that is, truth-preserving in every logically possible situation (C1), and its premises are purely
factual (C3). It uses two definitions: two situations have the same non-moral facts when they
agree on every claim counted as purely factual (C2), and the "ought" in a conclusion does real
work in a situation when changing only the moral facts could change whether the conclusion is
true (C4). It follows that in a valid argument with purely factual premises, the conclusion's
"ought" does no real work in any situation where the premises hold. Every argument from "is" to
"ought" therefore has a moral premise, has an idle "ought", or is invalid.

Each hypothesis is shown to be necessary, and neither definition is a free choice. Whoever
counts some claims as purely factual has thereby defined C2: it is the largest relation under
which those claims are purely factual, and the theorem for it implies the theorem for every
other such relation. C4 holds exactly when no purely factual truth about the situation logically
implies the conclusion or its negation, which is the is–ought question asked about one situation.
Rejecting C1 by leaving situations out is the same as adding a premise, which is not purely
factual whenever it lets an "ought" do work. For every "ought" whose meaning is given by possible
situations, leaving situations out so that "it ought to be that ψ" follows from consistent
premises built from atomic sentences by the connectives (with ψ such a sentence and not a
tautology) has one of three consequences: "follows" is no longer closed under uniform
substitution, or "it ought to be that ⊥" becomes valid, or "whatever is the case ought to be"
becomes valid. In Standard Deontic Logic the second is excluded, and after the third no "ought"
does real work. The result
is applied to standard arguments (Prior, Searle, Black, "ought implies can" and others), each
stated over an arbitrary setting with its reading as an explicit hypothesis, and the known result
for Standard Deontic Logic is derived as a special case. The Hilbert system for Standard Deontic
Logic is proved sound and strongly complete, so Hume's law also holds for derivations from
premises from which no contradiction can be derived. All proofs are machine-checked and use only
Lean's standard axioms.

A plain-language summary is in [`docs/summary.md`](docs/summary.md). The translation table,
[`docs/translation-table.md`](docs/translation-table.md), sets every definition beside its
English sentence.

## 1. Setting and conditions

A **setting** consists of a type of situations and a relation `sameFacts` ("the two situations
agree on every non-moral fact"). A **claim** is identified with the set of situations in which
it is true. The master theorem holds for every relation `sameFacts` (`master`); C2 says which
relation it is.

| | Kind | Lean (`HumesLaw/Barrier/Core.lean`) | English |
|---|---|---|---|
| C1 | hypothesis | `Valid Γ φ := ∀ s, (∀ γ ∈ Γ, γ s) → φ s` | An argument is valid if no possible situation makes all of its premises true and its conclusion false. |
| C2 | definition | `induced S F`: `sameFacts s t := ∀ γ ∈ F, (γ s ↔ γ t)` | Two situations agree on every non-moral fact if every claim counted as purely factual is true in both or false in both. |
| C3 | hypothesis | `Factual γ := ∀ s t, sameFacts s t → (γ s ↔ γ t)` | A claim is purely factual if whether it is true depends only on the non-moral facts. |
| C4 | definition | `DoesWorkAt φ s := ∃ t, sameFacts s t ∧ ¬ (φ t ↔ φ s)` | The "ought" in a conclusion does real work in a situation if changing only the moral facts of that situation could change whether the conclusion is true. |

C3 is a definition used in a hypothesis: the theorem assumes that the premises are purely
factual.

**Which situations count** (part of C1). The possible situations are all the logically or
conceptually possible ones, not just the ones that some theory says are metaphysically possible.
The theorems hold for every setting. Leaving situations out is equivalent to adding a premise
(`restrict_valid_iff`); that premise is not purely factual whenever it lets an "ought" do work
(`narrowing_not_factual`); and for every "ought" whose meaning is given by possible situations,
leaving situations out so that "it ought to be that ψ" follows from consistent premises built
from atomic sentences by the connectives (with ψ such a sentence and not a tautology) breaks
closure under uniform substitution, or validates "it ought to be that ⊥", or validates "whatever
is the case ought to be" (`Intensional.formality_trilemma`, §3.1).

## 2. Results

| Lean name | Statement |
|---|---|
| `master_of_class` | Whatever claims are counted as purely factual: if an argument is valid and its premises are counted as purely factual, then in every situation where the premises hold, the claims counted as purely factual settle the conclusion. The only inputs are the class of claims, premises from it, and validity. |
| `master` | The same for every `sameFacts` relation, with no assumption on it. It is a corollary of `master_of_class` (`settled_of_settled_induced`). |
| `classification_of_class` | Whatever claims are counted as purely factual, every argument has a premise not counted as purely factual, has an idle ought, or does not follow. |
| `classification` | Every argument has a moral premise (Bin 1), has an idle ought (Bin 2), or does not follow (Bin 3). At least one applies; the bins can overlap (`bins_overlap`). |
| `no_fourth_bin` | No argument is valid, has only factual premises, and has a conclusion that does work in some situation where the premises hold. |
| `repair_needs_bridge` | If added premises make an argument with factual premises valid, and its conclusion does work where all the premises hold, then some added premise is not factual. |
| `settled_iff_decided`, `doesWorkAt_iff_undecided` | The "ought" does real work in a situation exactly when no purely factual claim true there logically implies the conclusion or its negation. |
| `general_barrier` | Restall and Russell's general barrier theorem ("no fragile conclusion from satisfiable preserved premises"), as a corollary. |
| `master_of_preserved` | The master theorem needs only Restall and Russell's weaker "preserved" (truth carries *forward* along `sameFacts`). |
| `master_joint`, `classification_joint` | Russell's set-level form: it suffices that the premises *taken together* are factual. This is strictly more general (`jointlyFactual_strictly_weaker`). |

**The moral-premise category.** An argument is in Bin 1 when at least one premise is not purely
factual. The label describes the argument as written. The moral premise can appear in three
ways:

- **Stated:** written out in moral terms. This is the form the theorem calls for: any valid
  argument for a working moral "ought" needs a premise that is not purely factual
  (`no_fourth_bin`). Example: "It is wrong to cause needless suffering; this act causes needless
  suffering; so this act is wrong."
- **Unstated:** not written down. As written, the argument does not follow. It can be made
  valid, with its "ought" still doing real work, only by adding a premise that is not purely
  factual (`repair_needs_bridge`, `Gallery.missing_bridge`).
- **Embedded:** carried by a word that can sound factual, such as "murder", "cruel" or
  "promised". If the premise that uses the word is not purely factual, the argument is in Bin 1
  (`Gallery.Searle.readingC`).

For any reading of such a word, the argument falls under a listed case: its premises are not all
purely factual, its "ought" is idle, or its premises are purely factual and its "ought" does real
work where they hold, in which case it does not follow and its repair needs a moral premise
(`Gallery.readings_exhaustive`, `Gallery.working_verdict`; §4.1).

## 3. Hypotheses and definitions

### 3.1 The hypotheses are necessary

Drop either hypothesis of the master theorem and there are counterexamples
(`HumesLaw/Barrier/Supporting.lean`).

| Hypothesis | Necessity | What rejecting it involves |
|---|---|---|
| C1. The argument is valid. | `validity_needed`: with "valid" weakened to "true in the actual situation", the theorem fails. | Leaving situations out, or a notion of consequence other than truth-preservation in every logically possible situation. Leaving situations out is adding a premise (`validOn_iff_valid_insert`, `restrict_valid_iff`), and a premise that lets the "ought" do work is not purely factual (`narrowing_not_factual`). For every possible-situations reading of "ought", leaving situations out so that an "ought" follows from an "is" costs formality, makes a contradiction obligatory, or collapses "ought" into "is": see below. |
| C3. The premises are purely factual. | `factual_premises_needed`: without factual premises the theorem fails ("O q, therefore O q"). | Counting a premise as purely factual although a change in the moral facts alone could change its truth. |

**What leaving situations out costs** (`HumesLaw/Barrier/FormalityGeneral.lean`,
`HumesLaw/Barrier/Formality.lean`). A standard mark of *logical* consequence is formality:
closure under uniform substitution of formulas for atoms.

*For every possible-situations reading of "ought".* Take any language built from atoms by the
classical connectives and by any family of one-place operators, one of which is read as "ought",
and any semantics in which the truth of "it ought to be that φ" at a situation depends only on
that situation and on which situations make φ true (neighbourhood semantics). No deontic
principle is assumed. The Kripke semantics of Standard Deontic Logic is the special case where
"it ought to be that φ" says that φ holds at every ideal alternative (`Intensional.sat_ofSDL`).
Consequence over any class of frames is formal (`Intensional.substClosed_of_frameClass`). Let
`B` be any class of situations (pointed models) to which the situations are narrowed, and call a
sentence *Boolean* if it is built from atomic sentences by the connectives alone.

- If consequence over `B` is formal and Boolean premises entail "it ought to be that ψ" over `B`,
  with ψ Boolean, then the premises classically imply ψ, or "it ought to be that ⊥" holds at
  every situation of `B` (`Intensional.formal_ought_entailed`). So over a nonempty formal `B` at
  which no contradiction is obligatory, `O p` never follows from `q` for distinct atoms
  (`Intensional.no_formal_bridge`).
- **The trilemma** (`Intensional.formality_trilemma`). Suppose that over `B` a satisfiable set of
  Boolean premises entails "it ought to be that ψ", where ψ is Boolean and not a tautology. Then
  consequence over `B` is not closed under uniform substitution, or `B` validates "it ought to be
  that ⊥", or `B` validates `φ → O φ` for every φ ("whatever is the case ought to be"). If `B`
  also validates `O φ → ¬ O ¬ φ` ("obligations do not conflict"), the third horn makes "it ought
  to be that φ" and φ agree at every situation of `B` (`Intensional.collapse_ought_iff`).
- **Negative oughts** (`Intensional.formality_trilemma_negative`). If over `B` satisfiable
  Boolean premises entail "it is not the case that it ought to be that ψ", with ψ Boolean and
  satisfiable, then consequence over `B` is not formal, or `B` validates "it is not the case that
  it ought to be that ⊤", or `B` validates `O φ → φ` for every φ ("whatever ought to be is the
  case").
- **Every horn is inhabited.** Building "if q then it ought to be that p" into the situations
  yields `O p` from `q` and is not formal, for any atoms (`Intensional.bridgeNarrowing_not_formal`).
  The models where everything is obligatory are formal and validate "it ought to be that ⊥"
  (`Intensional.everythingOught_formal`, `Intensional.everythingOught_horn`). The models where
  "ought" means "is" are formal, yield `O p` from `p`, and validate both collapse principles
  (`Intensional.oughtIsIs_formal`, `Intensional.oughtIsIs_horn`). The models where nothing is
  obligatory are formal and validate "it is not the case that it ought to be that ⊤"
  (`Intensional.nothingOught_formal`, `Intensional.nothingOught_horn`).

*In Standard Deontic Logic* (`HumesLaw/Barrier/Formality.lean`), seriality excludes the middle
horns and the results are sharper. Consequence in SDL is formal (`Formality.entails_subst`), and
so is consequence over any class of frames (`Formality.substClosed_of_frameClass`). Let `B` be any
nonempty class of SDL situations.

- If consequence over `B` is formal, every argument valid over `B` stays valid when "it ought to
  be that φ" is read as "φ" (`Formality.formal_sound_for_collapse`, a semantic form of
  Makinson's theorem). So it yields "it ought to be that ψ" from ought-free premises only when ψ
  itself follows from them in SDL (`Formality.formal_ought_entailed`), and it never yields `O p`
  from `q` for distinct atoms (`Formality.no_formal_bridge`).
- **The dilemma** (`Formality.formality_dilemma`). Suppose that over `B` a satisfiable set of
  ought-free premises entails "it ought to be that ψ", where ψ is ought-free and not a logical
  truth. Then either consequence over `B` is not closed under uniform substitution, or `B`
  validates `φ → O φ` for every φ ("whatever is the case ought to be",
  `Formality.formal_ought_collapse`). In the second case "it ought to be that φ" and φ have the
  same truth value at every situation of `B` (`Formality.collapse_ought_iff`), and no "ought"
  does real work at any situation of `B` (`Formality.collapse_nothing_works`).
- **Negative oughts** (`Formality.formality_dilemma_negative`). If over `B` satisfiable
  ought-free premises entail "it is not the case that it ought to be that ψ" (the form of
  "p cannot be done, so it is not the case that p ought to be done"), with ψ ought-free and
  `¬ ψ` not a logical truth, then either consequence over `B` is not formal or `B` validates
  `O φ → φ` for every φ ("whatever ought to be is the case",
  `Formality.formal_negative_ought_collapse`).
- **Both horns are inhabited.** Building the bridge "if q then it ought to be that p" into the
  situations yields `O p` from `q` and is not formal (`Formality.bridgeNarrowing_not_formal`).
  The frames in which each world is its own only ideal alternative are formal
  (`Formality.identityFrames_substClosed`), yield `O p` from `p`
  (`Formality.identityFrames_bridge`), and validate `φ → O φ`
  (`Formality.identityFrames_collapse`). Reflexive frames do the same for negative oughts
  (`Formality.reflexiveFrames_substClosed`, `Formality.reflexiveFrames_bridge`,
  `Formality.reflexiveFrames_collapse`).

### 3.2 Neither definition is a free choice

| Definition | Backing | What rejecting it involves |
|---|---|---|
| C2. Same non-moral facts | Wherever the line between factual and other claims is drawn, the induced relation makes every claim on the factual side purely factual (`induced_factual`), it is the largest relation that does so (`induced_largest`), and it is an equivalence relation (`induced_equivalence`). In SDL, the same-facts relations are the ones induced by the ought-free sentences (`SDLInstance.narrow_sameFacts_iff_induced`, `SDLInstance.wide_sameFacts_iff_induced`). | Using some other relation under which the claims counted as factual are factual. The master theorem holds for every relation (`master`), and the induced relation gives its strongest form: whatever it settles, every such relation settles (`settled_of_settled_induced`), and whatever does work under such a relation does work under it (`doesWorkAt_induced`). |
| C4. Real work | The "ought" does real work in a situation exactly when no purely factual claim true there logically implies the conclusion or its negation (`settled_iff_decided`, `doesWorkAt_iff_undecided`). This uses that C2 is an equivalence relation (`induced_equivalence`); for a relation that is not, the equivalence can fail (`decided_needs_equivalence`). The global variant, "does work somewhere", makes the theorem false (`locality_needed`, `global_version_false`: Prior's inference). | Counting an "ought" as doing real work in a situation although a purely factual truth about that situation logically implies the conclusion or its negation. |

Further supporting results:

* **Non-vacuity.** `nonvacuous`, `moral_does_work_everywhere`, and in SDL
  `SDLInstance.ought_atom_does_work_everywhere`: some claims do real work in every situation.
* **Defined oughts and supervenience.** `idle_of_definition`, `idle_of_no_moral_variation`,
  `idle_of_supervenient_restriction`: if a moral claim is defined as a factual one, or
  supervenience is built into the situations, nothing ever does work.

Three positions accept the theorem and locate the disagreement elsewhere:

1. **Analytic naturalism and analytic divine command theory**, on which moral terms are defined
   by factual ones. Every argument for a defined "ought" has an idle ought, and the "ought" never
   does real work (`Gallery.AnalyticDefinition.idle`, `Gallery.AnalyticDefinition.never_works`,
   `Gallery.DivineCommand.readingB`). Whether such a definition is correct is Moore's open
   question.
2. **Thick concepts** ("cruel", "promised"), on which the premises are not purely factual, so the
   argument is in Bin 1 with an embedded moral premise (`Gallery.Searle.readingC`).
3. **Non-deductive accounts of moral knowledge**, whose relations of support are not validity
   (C1).

## 4. Applications

### 4.1 Standard arguments (`HumesLaw/Barrier/Gallery.lean`)

Every entry is a theorem over an **arbitrary setting** and arbitrary claims. Each reading of the
argument enters as an explicit hypothesis, and each verdict is derived from `idle_of_factual`,
`missing_bridge` and `classification`. Three cases recur:

- **(A)** wherever the premises hold, the facts settle the conclusion, as they do whenever the
  conclusion is purely factual (`Gallery.idle_of_factual`): Bin 2;
- **(B)** the premises are purely factual and the "ought" does real work where they hold: Bin 3,
  and the bridge premise that repairs the argument is not purely factual
  (`Gallery.working_verdict`): "3, then 1";
- **(C)** some premise is not purely factual: Bin 1.

Every argument in every setting is in (A), (B) or (C) (`Gallery.readings_exhaustive`), and a
valid argument is in (A) or (C) (`Gallery.valid_exhaustive`). Each entry has its own
exhaustiveness theorem (`exhaustive`). The small `Bool` models in each entry are witnesses that
each reading's hypotheses can be satisfied.

| Argument | Reading (hypothesis) | Bin | Lean (`Gallery.`…) |
|---|---|---|---|
| Prior: "p, therefore p or O q" | the premise is purely factual | 2 | `Prior.idle`; every reading: 1 or 2 (`Prior.exhaustive`) |
| Contradictory premises | every reading | 2 (vacuously) | `ContradictoryPremises.idle` |
| "Ought implies can" | the principle is a premise; "can" is purely factual; the negative ought does work where p cannot be done | 3, then 1 | `OughtImpliesCan.as_premise`, `OughtImpliesCan.oic_not_factual` |
| | the principle is logic | 2 | `OughtImpliesCan.as_logic` |
| Black's chess "should" | A: the instrumental "should" is purely factual | 2 | `BlackChess.readingA` |
| | B: the moral "should" does work where the premises hold | 3, then 1 | `BlackChess.readingB` |
| Searle's promise | A: the institutional "ought" is purely factual | 2 | `Searle.readingA` |
| | B: the moral "ought" does work where the premises hold | 3, then 1 | `Searle.readingB` |
| | C: "promised" is not purely factual | 1 (embedded) | `Searle.readingC` |
| Functional "good" (knife) | A: the functional "bad" is purely factual | 2 | `FunctionalGood.readingA` |
| | B: the moral "bad" does work where the premise holds | 3, then 1 | `FunctionalGood.readingB` |
| Analytic definition ("good" = "pleasant") | "good" is defined as a purely factual claim | 2; never does work | `AnalyticDefinition.idle`, `AnalyticDefinition.never_works` |
| Supervenience | as a premise, with "good" doing work where it holds | 1 | `Supervenience.as_premise` |
| | built into the situations | nothing does work | `Supervenience.built_in` |
| Neuroscience: "brain region X does Y, so Z is wrong" | A: "wrong" is purely factual | 2 | `Neuroscience.readingA` |
| | B: the moral "wrong" does work where the premise holds | 3, then 1 | `Neuroscience.readingB` |
| Divine command | A: the moral "ought" does work where God commands | 3, then 1 | `DivineCommand.readingA` |
| | B: "ought" is defined as "God commands" | 2 | `DivineCommand.readingB` |

"3, then 1" means: the argument as written does not follow, and the unstated premise needed to
repair it is a moral premise.

### 4.2 Standard Deontic Logic (`HumesLaw/Core.lean`, `HumesLaw/OughtImpliesCan.lean`, `HumesLaw/Barrier/SDLInstance.lean`)

`HumesLaw/Core.lean` proves Hume's law directly for propositional Standard Deontic Logic (SDL)
in the style of Schurz and of Restall and Russell: a satisfiable set of ought-free premises never
entails a *normative* formula (one that every pointed model can falsify by a same-facts
variant). Prior's `p ∨ O q` is valid from `p` but is neither descriptive nor normative
(`prior_mixed`). The converse also holds (`normative_iff_not_entailed`), and `⊥` is both
descriptive and normative (`bot_descriptive_and_normative`).

`HumesLaw/OughtImpliesCan.lean` adds a modality "can" with the frame condition for
`O φ → ◇ φ`. With only the atoms at the point counted as facts, the syntactic Hume's law fails
(`naive_humes_law_fails`) because locality fails (`narrow_locality_fails`). With all ought-free
truths counted as facts, it holds again (`Bridge.humes_law`). "Purely factual" in the sense of
C3 and "contains no ought" come apart once such a bridging principle is present.

`HumesLaw/Barrier/SDLInstance.lean` makes both logics instances of the abstract core.
Situations are pointed models `⟨M, w⟩` (in `Type 1`, hence the universe-polymorphic `Setting`).
Both same-facts relations are the ones induced by counting the ought-free sentences as purely
factual (`narrow_sameFacts_iff_induced`, `wide_sameFacts_iff_induced`). SDL consequence is C1
(`entails_iff_valid`), ought-free formulas are factual (`descriptive_factual`), and the global
"normative" is Restall and Russell's "fragile" (`normative_iff_fragile`).
`humes_law_via_barrier` and `bridge_humes_law_via_barrier` re-derive the two direct theorems
through the core; the direct proofs serve as independent cross-checks.
`settled_invariant_under_reinterpretation` connects the result to Pigden's criterion: in a valid
argument from descriptive premises, the conclusion's truth at any model of the premises survives
every serial reinterpretation of "ought" (`entailed_invariant_under_reinterpretation`).
`scope_replacement_counterexample` shows that a naive reading of Schurz's replacement criterion
fails for SDL's own theorems.

### 4.3 Formality (`HumesLaw/Barrier/FormalityGeneral.lean`, `HumesLaw/Barrier/Formality.lean`)

Uniform substitution and the substitution lemma (`Intensional.sat_subst`, `sat_subst`) for every
possible-situations reading of "ought" and for SDL, formality of every frame class, the formality
trilemma, and its sharper form for SDL, all as stated in §3.1.

### 4.4 Proof system (`HumesLaw/ProofSystem.lean`, `HumesLaw/Completeness.lean`)

A Hilbert system for SDL (classical propositional axioms, K, D, modus ponens, necessitation for
theorems), proved sound (`derives_sound`) and strongly complete (`completeness`). The
completeness proof builds the canonical model for KD (`canonical`, `truth_lemma`), with axiom D
giving seriality (`boxed_consistent`), and proves Lindenbaum's lemma from scratch by a tower
argument (`lindenbaum`, `tower_total`). So derivability is consequence (`derives_iff_entails`),
and a premise set is syntactically consistent exactly when it is satisfiable
(`consistent_iff_satisfiable`). Consequently no derivation leads from descriptive premises from
which `⊥` cannot be derived to a normative conclusion (`no_derivation_of_consistent`;
`no_derivation` is the same with satisfiable premises), and the local form holds
(`derivation_idle`).

## 5. Scope

* **Proofs and translations.** Lean checks the proofs. The translation table sets each
  definition beside its English sentence, so that each translation can be checked line by line.
  Neither definition is a free choice: C2 by `induced_largest` and `settled_of_settled_induced`,
  C4 by `doesWorkAt_iff_undecided`.
* **Where the line is drawn.** The classification holds wherever the line between purely
  factual and other claims is drawn (`classification_of_class`). Where it is drawn decides the
  bin of a given argument: in deontic logic with "can", "p cannot be done, so it is not the case
  that p ought to be done" has an idle ought when what can be done is counted as fact
  (`SDLInstance.oic_idle_wide`) and a moral premise when it is not
  (`SDLInstance.cannot_not_factual_narrow`).
* **Meaning.** Whether moral terms are definable in factual terms, and whether premises such as
  "Jones promised" or "that was cruel" are purely factual, are questions about meaning. Every
  answer to them falls under a listed case of each entry's exhaustiveness theorem (§4.1).
* **Neutrality.** No theorem assumes a moral premise: every result holds for every setting and
  every claim, whatever the facts concern. Any valid argument for a working "ought" needs a
  premise that is not purely factual (`no_fourth_bin`, `repair_needs_bridge`).
* **Short proofs.** The proofs are short, as Pigden's "true but not profound" assessment of
  Hume's law would predict. The weight of the result lies in the conditions, and §3 measures
  what each costs to reject.

## 6. Related work

Prior (1960) gave the counterexample `p ⊢ p ∨ O q` that any formal statement of Hume's law must
handle. Schurz (1997) proved Hume theses for families of deontic logics using a relevance
criterion. Pigden (1989, 2010) treats Hume's law as an instance of the conservativeness of
logic. Restall and Russell (2010) proved a general barrier theorem with "fragile" and
"preserved" sentences; `general_barrier` recovers it. Gratzl and Pavlović (2023) give a
proof-theoretic treatment using sequent calculi and cut admissibility.
`HumesLaw/Completeness.lean` connects the semantic and the derivational forms: the Hilbert system
for SDL is strongly complete, so Hume's law for derivations holds with syntactic consistency.

The closest result is Russell's (2023). As summarized in Pigden's review (2025), her Hume's law
states that a shift-insensitive premise set does not entail a shift-sensitive conclusion
"unless for all models M of Γ, every model N such that N is an s-shift of M, is such that φ is
true", and it applies "descriptive" to the premise set as a whole. The "unless" clause
corresponds to Bin 2, and the set-level notion to `JointlyFactual`, `master_joint` and
`classification_joint`.

Makinson (1971) proved that every consistent normal modal logic is contained in the logic of the
one-point reflexive frame or in that of the one-point irreflexive frame.
`Formality.formal_sound_for_collapse` proves the corresponding containment for consequence over
any nonempty class of serial pointed models that is closed under uniform substitution: whatever
follows also follows when "ought" is read as "is".

This formalization contributes the per-situation statement of the conditions in plain English,
the derivation of the same-facts relation from whatever claims are counted as purely factual, the
characterization of real work as the absence of any purely factual truth that logically decides
the conclusion, the explicit three-way classification, the formality dilemma for narrowed
situations, the treatment of standard arguments over arbitrary settings with each reading as a
hypothesis, and a machine-checked proof.

## 7. Verification

```sh
cd IsOught
lake build                       # checks every proof, prints and checks the axiom audit
scripts/axiom-audit.sh --check   # checks that docs/axiom-audit.txt matches the build
scripts/check-english.sh         # checks that the English sentences match the Lean doc comments
```

* Toolchain: Lean `v4.36.0`, pinned in `lean-toolchain`. No dependencies (no Mathlib).
* `lakefile.toml` sets `warningAsError = true`, so any warning fails the build, including
  `declaration uses 'sorry'`.
* `HumesLaw/Axioms.lean` runs `#print axioms` and `#assert_standard_axioms` on 177 main
  theorems. The second command (defined in `HumesLaw/AxiomCheck.lean`) fails the build if a
  theorem depends on anything beyond `propext`, `Classical.choice` and `Quot.sound`, in
  particular `sorryAx`.

Axiom audit (full output in `docs/axiom-audit.txt`):

| Theorems | Axioms |
|---|---|
| `master_of_class`, `master`, `master'`, `master_true`, `induced_factual`, `induced_largest`, `induced_equivalence`, `master_joint`, `no_fourth_bin`, `general_barrier`, `master_of_preserved`, `SDLInstance.local_humes_law`, `Formality.entails_subst`, `ProofSystem.deduction`, `Intensional.sat_ofSDL`, and 65 others (80 theorems) | none |
| `humes_law_via_barrier`, `bridge_humes_law_via_barrier`, the counterexamples of §3, and several gallery entries and witnesses (31 theorems) | `propext` only |
| `SDLInstance.narrow_sameFacts_iff_induced`, `Intensional.sat_subst`, `Intensional.substClosed_of_frameClass` and four other results on substitution and frame classes (7 theorems) | `propext`, `Quot.sound` |
| `classification`, `classification_of_class`, `classification_joint`, `repair_needs_bridge`, `settled_iff_decided`, `doesWorkAt_iff_undecided`, `doesWorkAt_iff_not_settled`, `valid_iff_no_counterexample`, `Gallery.missing_bridge`, `Gallery.readings_exhaustive` and the gallery results that use them, the formality results that use excluded middle, `ought_atom_does_work_everywhere`, `normative_iff_not_entailed`, the four proof-system results, and the completeness results except the deduction theorem, and the formality trilemmas (59 theorems) | `propext`, `Classical.choice`, `Quot.sound` |

`Classical.choice` appears where a proof uses excluded middle (case splits on whether a claim
holds, turning "not settled" into an explicit witness, the double-negation axiom of the proof
system) or picks an element (an atom in `Formality.formal_ought_collapse`, a formula in
`ProofSystem.lindenbaum`). Lean derives excluded middle from
`Classical.choice`, `propext` and `Quot.sound`, so the three appear together. `Quot.sound`
appears without `Classical.choice` in seven theorems, through function extensionality. The master theorem is
constructive in both forms.

## 8. Files

| File | Contents |
|---|---|
| `HumesLaw/Theory.lean` | Premise sets (`Theory`), with `∈`, `{·}`, `insert`, `∪`, `∅`, `image` |
| `HumesLaw/Barrier/Core.lean` | Conditions C1–C4, the same-facts relation induced by a class of claims, the master theorem in class and relation form, classification, the empty fourth bin, repairs, real work as logical undecidability, the general barrier theorem |
| `HumesLaw/Barrier/Supporting.lean` | Necessity of each hypothesis, narrowing as adding a premise, non-vacuity, defined oughts and supervenience, overlap of the bins |
| `HumesLaw/Barrier/Gallery.lean` | Standard arguments over arbitrary settings, each reading as a hypothesis, with exhaustiveness theorems and witness models |
| `HumesLaw/Barrier/SDLInstance.lean` | SDL and SDL with "can" as instances of the core |
| `HumesLaw/Barrier/FormalityGeneral.lean` | The formality trilemma for every possible-situations reading of "ought" |
| `HumesLaw/Barrier/Formality.lean` | Uniform substitution, formality of SDL consequence, the formality dilemma for SDL |
| `HumesLaw/Core.lean` | Direct formalization of Hume's law for SDL |
| `HumesLaw/OughtImpliesCan.lean` | SDL with "can" and the principle "ought implies can" |
| `HumesLaw/ProofSystem.lean` | Hilbert system for SDL and its soundness |
| `HumesLaw/Completeness.lean` | Lindenbaum's lemma, the canonical model for KD, strong completeness |
| `HumesLaw/AxiomCheck.lean`, `HumesLaw/Axioms.lean` | The axiom audit and its build-time check |
| `docs/summary.md` | Plain-language summary |
| `docs/translation-table.md` | Every definition beside its English sentence |
| `docs/axiom-audit.txt` | Full `#print axioms` output (177 theorems) |

## References

* M. Black, "The Gap Between 'Is' and 'Should'", *Philosophical Review* 73 (1964) 165–181.
* P. T. Geach, "Good and Evil", *Analysis* 17 (1956) 33–42.
* D. Makinson, "Some Embedding Theorems for Modal Logic", *Notre Dame Journal of Formal Logic*
  12 (1971) 252–254.
* N. Gratzl and E. Pavlović, "Is, Ought, and Cut", *Journal of Philosophical Logic* 52 (2023)
  1149–1169.
* G. E. Moore, *Principia Ethica*, Cambridge University Press (1903).
* C. Pigden, "Logic and the Autonomy of Ethics", *Australasian Journal of Philosophy* 67
  (1989) 127–151.
* C. Pigden, "On the Triviality of Hume's Law: A Reply to Gerhard Schurz", in C. Pigden (ed.),
  *Hume on Is and Ought*, Palgrave Macmillan (2010) 217–238.
* C. Pigden, review of G. Russell, *Barriers to Entailment*, *Notre Dame Philosophical Reviews*
  2025.11.8.
* A. N. Prior, "The Autonomy of Ethics", *Australasian Journal of Philosophy* 38 (1960) 199–206.
* G. Restall and G. Russell, "Barriers to Implication", in C. Pigden (ed.), *Hume on Is and
  Ought*, Palgrave Macmillan (2010) 243–259.
* G. Russell, "How to Prove Hume's Law", *Journal of Philosophical Logic* 51 (2022) 603–632.
* G. Russell, *Barriers to Entailment: Hume's Law and Other Limits to Logical Consequence*,
  Oxford University Press (2023).
* G. Schurz, *The Is–Ought Problem: An Investigation in Philosophical Logic*, Kluwer (1997).
* J. Searle, "How to Derive 'Ought' from 'Is'", *Philosophical Review* 73 (1964) 43–58.
