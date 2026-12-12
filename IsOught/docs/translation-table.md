# Translation table

Every definition the main result depends on, next to its English sentence. The aim is that a
reader who does not know Lean can check, line by line, that the mathematics says what the
English says. Lean checks the proofs. It cannot check this table: that part
is for a human.

Notation in the Lean column: `X.Sit` is the type of situations, `X.sameFacts s t` means "`s`
and `t` agree on every non-moral fact", a claim `φ` is a function from situations to
true/false, and `∀ γ ∈ Γ, γ s` means "every premise is true in situation `s`".

## The abstract core (`HumesLaw/Barrier/Core.lean`)

The English sentences below appear word for word in the Lean doc comments and in the
summary (`docs/summary.md`). `scripts/check-english.sh` checks this.

| Lean name | Lean (definition) | English |
|---|---|---|
| `Setting` (which situations count, part of C1) | a type `Sit` plus a relation `sameFacts` | The possible situations are all the logically or conceptually possible ones, not just the ones that some theory says are metaphysically possible. |
| `Claim X` | `X.Sit → Prop` | A claim is identified with the situations in which it is true. |
| `Valid Γ φ` (C1) | `∀ s, (∀ γ ∈ Γ, γ s) → φ s` | An argument is valid if no possible situation makes all of its premises true and its conclusion false. |
| `induced S F` (C2) | situations `S`; `sameFacts s t := ∀ γ ∈ F, (γ s ↔ γ t)` | Two situations agree on every non-moral fact if every claim counted as purely factual is true in both or false in both. |
| `Factual γ` (C3) | `∀ s t, sameFacts s t → (γ s ↔ γ t)` | A claim is purely factual if whether it is true depends only on the non-moral facts. |
| `Settled φ s` | `∀ t, sameFacts s t → (φ t ↔ φ s)` | In a situation, the non-moral facts settle a claim if every situation that agrees with it on every non-moral fact gives the claim the same truth value. |
| `DoesWorkAt φ s` (C4) | `∃ t, sameFacts s t ∧ ¬ (φ t ↔ φ s)` | The "ought" in a conclusion does real work in a situation if changing only the moral facts of that situation could change whether the conclusion is true. |
| `master_of_class` | `(∀ γ ∈ Γ, γ ∈ F) → Valid Γ φ → (∀ γ ∈ Γ, γ s) → Settled (X := induced S F) φ s` | Whatever claims are counted as purely factual, in every valid argument whose premises are all counted as purely factual, the conclusion's "ought" does no real work in any situation where the premises are true. |
| `master` | `Valid Γ φ → (∀ γ ∈ Γ, Factual γ) → (∀ γ ∈ Γ, γ s) → Settled φ s` | In every valid argument whose premises are all purely factual, the conclusion's "ought" does no real work in any situation where the premises are true. |
| `MoralPremise Γ` (Bin 1) | `∃ γ, γ ∈ Γ ∧ ¬ Factual γ` | Moral premise: at least one premise is not purely factual. |
| `IdleOught Γ φ` (Bin 2) | `∀ s, (∀ γ ∈ Γ, γ s) → Settled φ s` | Idle ought: in every situation where the premises are true, the non-moral facts already settle whether the conclusion is true. |
| `DoesNotFollow Γ φ` (Bin 3) | `¬ Valid Γ φ` | Doesn't follow: the argument is not valid. |
| `classification` | `MoralPremise Γ ∨ IdleOught Γ φ ∨ DoesNotFollow Γ φ` | Every argument is in at least one of the three bins. |
| `classification_of_class` | `(∃ γ, γ ∈ Γ ∧ γ ∉ F) ∨ IdleOught Γ φ ∨ DoesNotFollow Γ φ`, in `induced S F` | Whatever claims are counted as purely factual, every argument has a premise not counted as purely factual, has an idle ought, or does not follow. |
| `no_fourth_bin` | `¬ (Valid Γ φ ∧ (∀ γ ∈ Γ, Factual γ) ∧ ∃ s, (∀ γ ∈ Γ, γ s) ∧ DoesWorkAt φ s)` | No argument is valid, has only purely factual premises, and has a conclusion whose "ought" does real work in some situation where the premises are true. |
| `repair_needs_bridge` | `Factual Γ → Valid (Γ ∪ Δ) φ → (Γ ∪ Δ true at s) → DoesWorkAt φ s → ∃ δ ∈ Δ, ¬ Factual δ` | If adding premises to an argument with purely factual premises makes it valid, and its "ought" does real work in some situation where all the premises are true, then one of the added premises is not purely factual. |
| `settled_iff_decided` | `Equivalence sameFacts → (Settled φ s ↔ ∃ γ, Factual γ ∧ γ s ∧ (Valid {γ} φ ∨ Valid {γ} ¬φ))` | The non-moral facts settle a claim in a situation exactly when some purely factual claim true in that situation logically implies the claim or logically implies its negation. |
| `doesWorkAt_iff_undecided` | `Equivalence sameFacts → (DoesWorkAt φ s ↔ ¬ ∃ γ, Factual γ ∧ γ s ∧ (Valid {γ} φ ∨ Valid {γ} ¬φ))` | The "ought" in a conclusion does real work in a situation exactly when no purely factual claim true in that situation logically implies the conclusion or its negation. |

Why C2 is a definition, not an assumption:

| Lean name | Lean | English |
|---|---|---|
| `induced_factual` | `γ ∈ F → Factual (X := induced S F) γ` | Every claim counted as purely factual is purely factual in the induced setting. |
| `induced_largest` | `(∀ γ ∈ F, Factual (X := ⟨S, R⟩) γ) → R s t → (induced S F).sameFacts s t` | Every relation under which the claims counted as purely factual are purely factual relates only situations that the induced relation relates. |
| `induced_equivalence` | `Equivalence (induced S F).sameFacts` | The induced relation is an equivalence relation. |
| `settled_of_settled_induced` | `(∀ γ ∈ F, Factual γ) → Settled (X := induced X.Sit F) φ s → Settled φ s` | Whatever the induced relation settles, every relation that makes the claims in `F` purely factual settles too. |
| `doesWorkAt_induced` | `(∀ γ ∈ F, Factual γ) → DoesWorkAt φ s → DoesWorkAt (X := induced X.Sit F) φ s` | An "ought" that does work under such a relation does work under the induced relation. |

Restall & Russell's vocabulary, for readers of the literature:

| Lean name | Lean | English |
|---|---|---|
| `Preserved γ` | `∀ s t, sameFacts s t → γ s → γ t` | Truth carries over to every situation with the same non-moral facts. Equivalent to `Factual` when `sameFacts` is symmetric (`factual_iff_preserved`). |
| `Fragile φ` | `∀ s, ∃ t, sameFacts s t ∧ ¬ φ t` | Every situation has a variant with the same non-moral facts where the claim is false. This is the *global* notion of "normative" in `HumesLaw/Core.lean`. |
| `general_barrier` | preserved premises, satisfiable, fragile conclusion ⟹ not valid | Restall & Russell's general barrier theorem, as a corollary of `master`. |
| `allOf Γ` | `fun s => ∀ γ ∈ Γ, γ s` | The claim that all the premises are true. |
| `JointlyFactual Γ` | `Factual (allOf Γ)` | The premises, taken together, are purely factual. This is Russell's (2023) set-level notion of a descriptive premise set, as reported in Pigden's review. |
| `master_joint` | `Valid Γ φ → JointlyFactual Γ → (∀ γ ∈ Γ, γ s) → Settled φ s` | The master theorem for premises taken together (compare Russell's "unless" clause). |
| `classification_joint` | `¬ JointlyFactual Γ ∨ IdleOught Γ φ ∨ DoesNotFollow Γ φ` | The finer classification. Bin 1 becomes "the premises taken together are not purely factual". |

## Supporting results (`HumesLaw/Barrier/Supporting.lean`)

| Lean name | English |
|---|---|
| `twoLayer F N` | A setting where a situation is a non-moral state together with a moral state, every combination is possible, and the facts are the same when the non-moral states are equal. |
| `ActuallyValid actual Γ φ` | "Follows" weakened to: if the premises are true in the actual situation, so is the conclusion. |
| `ValidOn B Γ φ` | Valid over only the situations where `B` holds. |
| `Setting.restrict X B` | The same setting, with the situations narrowed to those where `B` holds. |
| `factual_premises_needed` | Without factual premises, the master theorem fails ("O q, therefore O q"). |
| `validity_needed` | With "true in the actual situation" in place of validity, the master theorem fails. |
| `locality_needed`, `global_version_false` | With a global "does work somewhere" in place of the local notion, the master theorem fails (Prior). |
| `decided_needs_equivalence` | For a same-facts relation that is not an equivalence relation, "settled" and "logically decided by a factual truth" can come apart. |
| `validOn_iff_valid_insert`, `restrict_valid_iff` | Narrowing the situations to those where `B` holds is the same as adding `B` as a premise. |
| `narrowing_not_factual` | A narrowing that lets the "ought" do work is not purely factual. |
| `nonvacuous`, `moral_does_work_everywhere` | Some claims do real work in every situation. |
| `idle_of_definition` | A moral claim *defined* as a factual claim never does real work. |
| `idle_of_no_moral_variation`, `idle_of_supervenient_restriction` | If no two possible situations differ only morally (for instance, because supervenience is built into the situations), no claim ever does real work. |
| `bins_overlap` | The bins can overlap. |
| `jointlyFactual_strictly_weaker` | Two premises can each fail to be purely factual and still be purely factual together ("p or O q", "p or not O q"). |

## The gallery (`HumesLaw/Barrier/Gallery.lean`)

Every entry is stated for an arbitrary setting `X` and arbitrary claims; each reading is a
hypothesis of the theorem.

| Lean name | Lean | English |
|---|---|---|
| `bridge Γ m` | `fun s => (∀ γ ∈ Γ, γ s) → m s` | The bridge premise: whenever all the premises hold, the conclusion holds. |
| `missing_bridge` | factual `Γ`, true at `s`, `DoesWorkAt m s` ⟹ `DoesNotFollow Γ m ∧ Valid (insert (bridge Γ m) Γ) m ∧ MoralPremise (insert (bridge Γ m) Γ)` | An argument from purely factual premises whose "ought" does work where they hold does not follow; the bridge premise repairs it and is not purely factual. |
| `idle_of_factual` | `Factual φ → IdleOught Γ φ` | A purely factual conclusion is idle in every argument. |
| `WorkingOught Γ φ` | `(∀ γ ∈ Γ, Factual γ) ∧ ∃ s, (∀ γ ∈ Γ, γ s) ∧ DoesWorkAt φ s` | Case (B): purely factual premises, and an "ought" that does work where they hold. |
| `working_verdict` | `WorkingOught Γ φ → DoesNotFollow Γ φ ∧ …` | In case (B), the argument does not follow, and its bridge premise is not purely factual. |
| `readings_exhaustive` | `MoralPremise Γ ∨ IdleOught Γ φ ∨ WorkingOught Γ φ` | Every argument in every setting is in case (A), (B) or (C). |
| `valid_exhaustive` | `Valid Γ φ → MoralPremise Γ ∨ IdleOught Γ φ` | A valid argument is in case (A) or (C). |
| `<Entry>.readingA`, `readingB`, `readingC`, `as_premise`, `as_logic`, `built_in`, `idle` | the reading's hypothesis ⟹ the bin | The verdict for that reading, in every setting. |
| `<Entry>.exhaustive` | `MoralPremise … ∨ IdleOught … ∨ WorkingOught …` for the entry's premises | Every reading of the entry falls under a listed case. |
| `<Entry>.witness`, `<Entry>.Witness.*` | a `Bool` model satisfying the hypotheses | The reading's hypotheses can be met. |

## The SDL instance (`HumesLaw/Barrier/SDLInstance.lean`)

| Lean name | Lean | English |
|---|---|---|
| `narrow Atom` | situations `(M : Model Atom) × M.W`; same facts = `SameFacts` | SDL as a setting: a situation is a pointed Kripke model, and the facts are the atoms true at the point. |
| `claim φ` | `fun s => sat s.1 s.2 φ` | The claim an SDL formula expresses. |
| `narrow_sameFacts_iff_induced` | `narrow`'s same facts = `induced` by the descriptive formulas | SDL's same-facts relation is the one defined by counting the ought-free sentences as purely factual. |
| `wide Atom` | bridge-logic pointed models; same facts = agree on every ought-free formula | SDL with "can", where facts include what can and cannot be done. |
| `wide_sameFacts_iff_induced` | `wide`'s same facts = `induced` by the ought-free formulas | The same, for SDL with "can". |
| `reinterpret M R' _` | `M` with ideality relation `R'` | The same worlds and facts, with "ought" reinterpreted. |
| `scope_replacement_counterexample` | `∅ ⊨ ¬O⊥` but not `∅ ⊨ ¬Op` | Replacing what is in the scope of "ought", read naively, does not preserve validity in SDL. |

## Formality for every possible-situations reading of "ought" (`HumesLaw/Barrier/FormalityGeneral.lean`)

| Lean name | Lean | English |
|---|---|---|
| `Intensional.Formula Atom Op` | atoms, `⊥`, `¬`, `∧`, `∨`, `→`, `box k φ` for each `k : Op` | Sentences with the classical connectives and any family of one-place operators. |
| `Intensional.Model` | worlds `W`, valuation `val`, and `N k w : (W → Prop) → Prop` | A model: for each operator and world, an arbitrary condition on sets of worlds. |
| `Intensional.sat` | `sat M w (box k φ) := M.N k w (fun u => sat M u φ)` | "`k` of φ" is true at a world iff the set of worlds where φ is true meets that world's condition. |
| `Intensional.sat_ofSDL` | `HumesLaw.sat M w φ ↔ sat (ofKripke M) w (ofSDL φ)` | The Kripke semantics of Standard Deontic Logic is a special case. |
| `Formula.Boolean` | no operator occurs | Built from atomic sentences by the connectives alone. |
| `Intensional.substClosed_of_frameClass` | `FrameClass B → SubstClosed B` | Consequence over any class of frames is formal. |
| `Intensional.formal_ought_entailed` | formal `B`, Boolean `Γ`, `ψ`: `EntailsOn B Γ (O ψ)` ⟹ `Γ` classically implies `ψ`, or `EntailsOn B ∅ (O ⊥)` | A formal narrowing yields an ought from Boolean premises only when they imply its content, unless it makes a contradiction obligatory. |
| `Intensional.no_formal_bridge` | formal, nonempty, `¬ O ⊥` valid, `q ≠ p` ⟹ `¬ EntailsOn B {q} (O p)` | Where no contradiction is obligatory, no formal narrowing yields "it ought to be that p" from "q". |
| `Intensional.formality_trilemma` | `¬ SubstClosed B ∨ EntailsOn B ∅ (O ⊥) ∨ ∀ χ, EntailsOn B ∅ (χ → O χ)` | A narrowing that yields an ought from an is is not formal, or makes a contradiction obligatory, or validates "whatever is the case ought to be". |
| `Intensional.collapse_ought_iff` | with `O χ → ¬ O ¬ χ`: `sat M w (O χ) ↔ sat M w χ` in `B` | With "obligations do not conflict", the collapse makes "ought" and "is" agree. |
| `Intensional.formality_trilemma_negative` | `¬ SubstClosed B ∨ EntailsOn B ∅ (¬ O ⊤) ∨ ∀ χ, EntailsOn B ∅ (O χ → χ)` | The same for negative oughts. |
| `Intensional.bridgeNarrowing_not_formal`, `everythingOught_*`, `oughtIsIs_*`, `nothingOught_*` | witnesses | Every horn is inhabited. |

## Formality in Standard Deontic Logic (`HumesLaw/Barrier/Formality.lean`)

| Lean name | Lean | English |
|---|---|---|
| `Formula.subst σ φ` | replace each atom `a` by `σ a` | Uniform substitution of formulas for atoms. |
| `entails_subst` | `Γ ⊨ φ → Γ.image (subst σ) ⊨ subst σ φ` | SDL consequence is closed under uniform substitution (formal). |
| `EntailsOn B Γ φ` | `∀ M w, B ⟨M, w⟩ → (∀ γ ∈ Γ, sat M w γ) → sat M w φ` | Consequence over the situations in a class `B` only (a narrowing). |
| `SubstClosed B` | `EntailsOn B` is closed under uniform substitution | Consequence over `B` is formal. |
| `substClosed_of_frameClass` | `FrameClass B → SubstClosed B` | Consequence over any class of frames is formal. |
| `collapseModel v` | one world, its own ideal alternative, valuation `v` | "Ought" read as "is". |
| `formal_sound_for_collapse` | `SubstClosed B → (∃ s, B s) → EntailsOn B Γ φ → (Γ true in collapseModel v → φ true there)` | Formal consequence over a nonempty class stays valid when "ought" is read as "is". |
| `formal_ought_entailed` | ought-free `Γ`, `ψ`: `EntailsOn B Γ (O ψ) → Γ ⊨ ψ` | A formal narrowing yields "it ought to be that ψ" from ought-free premises only when ψ already follows from them. |
| `no_formal_bridge` | `q ≠ p → ¬ EntailsOn B {q} (O p)` | No formal narrowing yields "it ought to be that p" from "q". |
| `formal_ought_collapse` | satisfiable ought-free `Γ`, ought-free non-valid `ψ`, `EntailsOn B Γ (O ψ)` ⟹ `∀ χ, EntailsOn B ∅ (χ → O χ)` | A formal narrowing that yields an ought from an is validates "whatever is the case ought to be". |
| `collapse_ought_iff`, `collapse_nothing_works` | then `sat M w (O χ) ↔ sat M w χ` in `B`, and nothing does work in `B` | Then "ought" and "is" agree at every situation of `B`, and no "ought" does real work there. |
| `formality_dilemma` | `¬ SubstClosed B ∨ (collapse ∧ nothing works)` | A narrowing that yields an ought from an is either is not formal or collapses "ought" into "is". |
| `formal_negative_ought_collapse`, `formality_dilemma_negative` | the same for `¬ O ψ`, with `O χ → χ` | The same for negative oughts, with "whatever ought to be is the case". |
| `bridgeNarrowing_not_formal` | `q ≠ p → ¬ SubstClosed (bridgeNarrowing q p)` | Building "if q then it ought to be that p" into the situations is not formal. |
| `identityFrames_substClosed`, `identityFrames_bridge`, `identityFrames_collapse` | formal; `{p} ⊨ O p`; `⊨ χ → O χ` | Frames where each world is its own only ideal alternative: formal, yield an ought from an is, and validate "whatever is the case ought to be". |
| `reflexiveFrames_substClosed`, `reflexiveFrames_bridge`, `reflexiveFrames_collapse` | formal; `{¬ p} ⊨ ¬ O p`; `⊨ O χ → χ` | Reflexive frames: the same for negative oughts. |

## The direct SDL formalization (`HumesLaw/Core.lean`)

| Lean name | Lean | English |
|---|---|---|
| `Formula` | atoms, `⊥`, `¬`, `∧`, `∨`, `→`, `O` | Sentences of propositional deontic logic. |
| `Model` | worlds `W`, ideality relation `R`, valuation `val`, seriality | A Kripke model of Standard Deontic Logic. `R w v`: `v` is an ideal alternative to `w`. |
| `sat M w φ` | the usual clauses; `O φ` true iff `φ` holds at every ideal alternative | `φ` is true at world `w` of model `M`. |
| `Γ ⊨ φ` | every pointed model of `Γ` satisfies `φ` | `φ` follows from `Γ`. |
| `Formula.Descriptive` | contains no `O` | Purely factual, as a matter of syntax. |
| `SameFacts M w M' w'` | `M.val w = M'.val w'` | The same atoms are true at the two points. |
| `Normative φ` | every pointed model has a same-facts variant where `φ` is false | Ought-fragile (global). |
| `Mixed φ` | not descriptive and not normative | Mentions "ought", but the facts can settle it. |

## The proof system (`HumesLaw/ProofSystem.lean`, `HumesLaw/Completeness.lean`)

| Lean name | English |
|---|---|
| `IsAxiom` | Classical propositional axioms, plus K (`O(φ → ψ) → (Oφ → Oψ)`) and D (`Oφ → ¬O¬φ`). |
| `Theorem` | Axioms, closed under modus ponens and necessitation. |
| `Derives Γ φ` | `φ` can be derived from premises `Γ` by theorems and modus ponens. |
| `derives_sound` | Whatever can be derived also follows (soundness). |
| `no_derivation` | No derivation leads from satisfiable descriptive premises to a normative conclusion. |
| `Consistent Γ` | No derivation of `⊥` from `Γ`. |
| `lindenbaum` | Every consistent set of premises is contained in a maximal consistent set. |
| `canonical`, `truth_lemma` | The canonical model: worlds are maximal consistent sets, and a formula is true at one iff it belongs to it. |
| `completeness` | Whatever follows from a set of premises can be derived from it. |
| `derives_iff_entails` | Derivability is consequence. |
| `consistent_iff_satisfiable` | A set of premises is consistent exactly when it is satisfiable. |
| `no_derivation_of_consistent` | No derivation leads from descriptive premises from which `⊥` cannot be derived to a normative conclusion. |
