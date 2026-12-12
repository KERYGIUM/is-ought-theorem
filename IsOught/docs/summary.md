# No "ought" from "is": a plain-language summary

*A summary of the machine-checked result in `HumesLaw/Barrier/Core.lean`. Every English
sentence that `HumesLaw/Barrier/Core.lean` attaches to a definition or theorem appears here word
for word; `scripts/check-english.sh` verifies this. The Lean name of the theorem behind each
claim is given in brackets.*

## Conditions

The theorem has two hypotheses (1 and 3) and two definitions (2 and 4).

1. **Valid.** An argument is valid if no possible situation makes all of its premises true and its conclusion false.
2. **Same facts.** Two situations agree on every non-moral fact if every claim counted as purely factual is true in both or false in both.
3. **Purely factual.** A claim is purely factual if whether it is true depends only on the non-moral facts.
4. **Real work.** The "ought" in a conclusion does real work in a situation if changing only the moral facts of that situation could change whether the conclusion is true.

A helper term: In a situation, the non-moral facts settle a claim if every situation that agrees with it on every non-moral fact gives the claim the same truth value.

**Which situations count.** The possible situations are all the logically or conceptually possible ones, not just the ones that some theory says are metaphysically possible. (Hume's law concerns what follows *by logic alone*. Leaving situations out is equivalent to adding a premise, and that premise is not purely factual whenever it lets an "ought" do real work [`restrict_valid_iff`, `narrowing_not_factual`]. For any "ought" whose meaning is given by possible situations, leaving situations out so that "it ought to be that ψ" follows from consistent premises built from atomic sentences by the connectives, with ψ such a sentence and not a logical truth, does one of three things. Either "follows" stops being closed under uniform substitution, so that it depends on which particular sentences are involved and not only on their logical form; or "a contradiction ought to be the case" becomes valid; or "whatever is the case ought to be" becomes valid [`formality_trilemma`]. In Standard Deontic Logic the second option is ruled out, and after the third no "ought" does real work at all [`formality_dilemma`]. All machine-checked.)

## Why the two definitions are the right ones (machine-checked)

- Same facts: whoever calls some premises purely factual has drawn a line between claims, and the line alone defines this relation. Every claim on the factual side is then purely factual, and every other relation that makes them all purely factual relates only situations that this one relates [`induced_factual`, `induced_largest`]. It is an equivalence relation [`induced_equivalence`].
- Real work: The non-moral facts settle a claim in a situation exactly when some purely factual claim true in that situation logically implies the claim or logically implies its negation. So: The "ought" in a conclusion does real work in a situation exactly when no purely factual claim true in that situation logically implies the conclusion or its negation. [`settled_iff_decided`, `doesWorkAt_iff_undecided`] This is the is–ought question itself, asked about one situation.

## Theorem (machine-checked)

In every valid argument whose premises are all purely factual, the conclusion's "ought" does no real work in any situation where the premises are true. [`master`]

Stated with nothing but the line between factual and other claims, the premises and validity as inputs: Whatever claims are counted as purely factual, in every valid argument whose premises are all counted as purely factual, the conclusion's "ought" does no real work in any situation where the premises are true. [`master_of_class`]

## Classification

- Moral premise: at least one premise is not purely factual.
- Idle ought: in every situation where the premises are true, the non-moral facts already settle whether the conclusion is true.
- Doesn't follow: the argument is not valid.

Every argument is in at least one of the three bins. [`classification`] An argument can be in
more than one: an invalid argument with a moral premise is in two [`bins_overlap`]. Wherever the
line is drawn: Whatever claims are counted as purely factual, every argument has a premise not counted as purely factual, has an idle ought, or does not follow. [`classification_of_class`] A finer version, also proved, considers the
premises *taken together*, as Russell does; premises whose moral parts cancel out then count as
purely factual [`classification_joint`, `jointlyFactual_strictly_weaker`].

No argument is valid, has only purely factual premises, and has a conclusion whose "ought" does real work in some situation where the premises are true. [`no_fourth_bin`]

**Repairs.** If adding premises to an argument with purely factual premises makes it valid, and its "ought" does real work in some situation where all the premises are true, then one of the added premises is not purely factual. [`repair_needs_bridge`]

## The moral-premise category

An argument is in this category when at least one premise is not purely factual. The label
describes the argument as written. The moral premise can appear in three ways:

- **Stated:** written out in moral terms. This is the form the theorem calls for: any valid
  argument for a working moral "ought" needs a premise that is not purely factual
  [`no_fourth_bin`]. Example: "It is wrong to cause needless suffering; this act causes needless
  suffering; so this act is wrong."
- **Unstated:** not written down. As written, the argument does not follow. It can be made
  valid, with its "ought" still doing real work, only by adding a premise that is not purely
  factual [`repair_needs_bridge`].
- **Embedded:** carried by a word that can sound factual, such as "murder", "cruel" or
  "promised". If the premise that uses the word is not purely factual, the argument has a moral
  premise [`Searle.readingC`].

However such a word is read, the argument lands in a listed case: a premise is not purely
factual, or the "ought" is idle, or the premises are purely factual and the "ought" does real
work where they hold, so that the argument does not follow and its repair needs a moral premise
[`readings_exhaustive`, `working_verdict`].

## What rejecting a condition involves

**The two hypotheses are necessary.** Drop either one and there are counterexamples
(machine-checked).

| Hypothesis | Proved | What rejecting it involves |
|---|---|---|
| 1. Valid | With "valid" weakened to "true in the actual situation", the theorem fails [`validity_needed`]. Leaving situations out is equivalent to adding a premise, and any such premise that lets the "ought" do work is itself not purely factual [`restrict_valid_iff`, `narrowing_not_factual`]. For any "ought" whose meaning is given by possible situations, leaving situations out so that an "ought" follows from an "is" gives up closure under uniform substitution, or makes "a contradiction ought to be the case" valid, or makes "whatever is the case ought to be" valid [`formality_trilemma`]; in Standard Deontic Logic the second is ruled out and after the third no "ought" does real work [`formality_dilemma`]. | Using a notion of "follows" other than truth in every logically possible situation. |
| 3. Purely factual premises | Without purely factual premises, the theorem fails ("O q, therefore O q") [`factual_premises_needed`]. | Counting a premise as purely factual even though changing only the moral facts could change whether it is true. |

**Neither definition is a free choice.**

| Definition | Proved | What rejecting it involves |
|---|---|---|
| 2. Same facts | Any line between factual and other claims defines this relation, it is the largest one under which the claims on the factual side are purely factual, and it is an equivalence relation [`induced_factual`, `induced_largest`, `induced_equivalence`]. | Using another relation under which those claims are purely factual. The theorem holds for every relation [`master`], and this one gives its strongest form [`settled_of_settled_induced`, `doesWorkAt_induced`]. |
| 4. Real work | Real work in a situation is exactly the absence of any purely factual truth about that situation that logically implies the conclusion or its negation [`doesWorkAt_iff_undecided`]. With "does work in *some* situation" in place of the situation under discussion, the theorem fails (Prior's example) [`locality_needed`, `global_version_false`]. | Counting a conclusion's "ought" as doing real work in a situation although some purely factual truth about that situation logically implies the conclusion or its negation. |

Three well-known positions accept the theorem and locate the disagreement elsewhere:

1. **Moral terms are defined by factual ones** (analytic naturalism; analytic divine command
   theory). On this view an argument for a moral conclusion lands in "idle ought", and its
   "ought" never does real work [`AnalyticDefinition.idle`, `AnalyticDefinition.never_works`,
   `DivineCommand.readingB`]. Whether such a definition is correct is Moore's open question.
2. **Some words are both factual and evaluative** (thick concepts such as "cruel", "rude",
   "promised"). On this view the premise is not purely factual, which places the argument in
   "moral premise" (embedded) [`Searle.readingC`]. The moral content entered through that
   premise.
3. **Moral knowledge is not only deductive** (evidence, intuition, reflective equilibrium). The
   theorem concerns logical validity. It says that facts never logically guarantee an "ought"
   that does real work [`no_fourth_bin`].

## Examples (each machine-checked for every setting, with the reading as a hypothesis)

| Argument | Bin |
|---|---|
| "Tea-drinking is common in England, so tea-drinking is common in England or New Zealanders ought to be shot" (Prior) | Idle ought, whenever the premise is purely factual [`Prior.idle`] |
| "I cannot fly, so it is not the case that I ought to fly" | Idle ought if "ought implies can" is part of logic [`OughtImpliesCan.as_logic`]; otherwise doesn't follow, and the unstated premise is a moral premise [`OughtImpliesCan.as_premise`, `OughtImpliesCan.oic_not_factual`] |
| "Fischer wants to mate; only the queen move mates; so he should move the queen" (Black) | Idle ought (means–end "should") [`BlackChess.readingA`]; doesn't follow (moral "should") [`BlackChess.readingB`] |
| "Jones said 'I promise to pay', so Jones ought to pay" (Searle) | Depends on the reading: idle ought (rules-of-the-game "ought") [`Searle.readingA`]; doesn't follow (moral "ought") [`Searle.readingB`]; or embedded moral premise ("promised" already moral) [`Searle.readingC`] |
| "This knife does not cut, so it is a bad knife" | Idle ought (functional "bad") [`FunctionalGood.readingA`]; doesn't follow (moral "bad") [`FunctionalGood.readingB`] |
| "This brain region does X, so Z is wrong" | Doesn't follow (moral "wrong"), and the unstated premise needed to repair it is a moral premise [`Neuroscience.readingB`]; idle ought if "wrong" is defined by brain facts [`Neuroscience.readingA`] |
| "God commands X, so you ought to do X" | Doesn't follow (moral "ought"), and the unstated premise needed to repair it is a moral premise [`DivineCommand.readingA`]. Idle ought if "ought" is *defined* as "commanded by God" [`DivineCommand.readingB`] |

For each example, every reading in every setting lands in one of three cases: a premise is not
purely factual; the "ought" is idle; or the premises are purely factual and the "ought" does real
work where they hold, so that the argument does not follow and its repair needs a moral premise
[`exhaustive`, one per example]. Small concrete models show that the hypotheses of each reading
can be met.

## Scope

- **A limit on logic.** The result concerns what logic alone can deliver: validity, truth in
  every logically possible situation (condition 1).
- **Neutral between moral views.** No theorem assumes a moral premise; each holds whatever the
  facts concern. Any valid argument for a working "ought" needs a premise that is not purely
  factual [`no_fourth_bin`].
- **Short proofs.** The proofs are short. The weight of the result lies in the conditions,
  each stated in one sentence, and the tables above measure what each costs to reject.
- **Agreement with published work.** Gillian Russell's version of Hume's law (*Barriers to
  Entailment*, 2023, as summarized in Charles Pigden's review) has the same shape: no
  entailment from descriptive premises to a normative conclusion *unless* the conclusion is
  already fixed wherever the premises hold. That "unless" case is the idle-ought bin
  [`master_joint`].
- **Proofs and translations.** Lean checks the proofs. The translation table
  (`docs/translation-table.md`) sets every definition beside its English sentence so that each
  translation can be checked line by line.
