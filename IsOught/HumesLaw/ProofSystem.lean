/-
Copyright (c) 2026. Released under the MIT license.
-/
import HumesLaw.Barrier.SDLInstance

/-!
# A proof-rule version

Some readers take Hume's "deduction" to mean derivation by rules, not truth-preservation in
models. This file gives SDL a standard Hilbert-style proof system and proves it **sound**:
anything derivable from premises `Γ` is a semantic consequence of `Γ`. Hume's law for
derivations then follows from Hume's law for consequence.

* `derives_sound`: `Derives Γ φ → Γ ⊨ φ`.
* `no_derivation`: no derivation of a normative conclusion from satisfiable descriptive premises.
* `derivation_idle`: the local form. If descriptive premises derive `φ`, the facts settle `φ` at
  every model of the premises.

**Completeness.** `HumesLaw.Completeness` proves the system strongly complete, so that
derivability and consequence coincide (`HumesLaw.ProofSystem.derives_iff_entails`) and
"satisfiable" in `no_derivation` can be read as "no derivation of `⊥`"
(`HumesLaw.ProofSystem.no_derivation_of_consistent`). A proof-theoretic treatment using cut
elimination and the subformula property is Gratzl & Pavlović, "Is, Ought, and Cut" (*Journal of
Philosophical Logic*, 2023).
-/

namespace HumesLaw.ProofSystem

open HumesLaw HumesLaw.Barrier

variable {Atom : Type}

/-- The axiom schemas of SDL: classical propositional logic for `→, ¬, ∧, ∨, ⊥`, plus
`K: O(φ → ψ) → (O φ → O ψ)` and `D: O φ → ¬ O ¬ φ`. -/
inductive IsAxiom : Formula Atom → Prop
  | k1 (φ ψ : Formula Atom) : IsAxiom (.imp φ (.imp ψ φ))
  | k2 (φ ψ χ : Formula Atom) :
      IsAxiom (.imp (.imp φ (.imp ψ χ)) (.imp (.imp φ ψ) (.imp φ χ)))
  | dne (φ : Formula Atom) : IsAxiom (.imp (.imp (.imp φ .bot) .bot) φ)
  | negIntro (φ : Formula Atom) : IsAxiom (.imp (.imp φ .bot) (.neg φ))
  | negElim (φ : Formula Atom) : IsAxiom (.imp (.neg φ) (.imp φ .bot))
  | andIntro (φ ψ : Formula Atom) : IsAxiom (.imp φ (.imp ψ (.and φ ψ)))
  | andElimL (φ ψ : Formula Atom) : IsAxiom (.imp (.and φ ψ) φ)
  | andElimR (φ ψ : Formula Atom) : IsAxiom (.imp (.and φ ψ) ψ)
  | orIntroL (φ ψ : Formula Atom) : IsAxiom (.imp φ (.or φ ψ))
  | orIntroR (φ ψ : Formula Atom) : IsAxiom (.imp ψ (.or φ ψ))
  | orElim (φ ψ χ : Formula Atom) :
      IsAxiom (.imp (.imp φ χ) (.imp (.imp ψ χ) (.imp (.or φ ψ) χ)))
  | K (φ ψ : Formula Atom) : IsAxiom (.imp (.ought (.imp φ ψ)) (.imp (.ought φ) (.ought ψ)))
  | D (φ : Formula Atom) : IsAxiom (.imp (.ought φ) (.neg (.ought (.neg φ))))

/-- Theorems of SDL: axioms, closed under modus ponens and necessitation. -/
inductive Theorem : Formula Atom → Prop
  | ax {φ : Formula Atom} : IsAxiom φ → Theorem φ
  | mp {φ ψ : Formula Atom} : Theorem (.imp φ ψ) → Theorem φ → Theorem ψ
  | nec {φ : Formula Atom} : Theorem φ → Theorem (.ought φ)

/-- Derivations from premises: premises and theorems, closed under modus ponens.
Necessitation applies only to theorems, not to premises, which is the standard *local*
consequence relation of modal logic. -/
inductive Derives (Γ : Theory (Formula Atom)) : Formula Atom → Prop
  | premise {φ : Formula Atom} : φ ∈ Γ → Derives Γ φ
  | thm {φ : Formula Atom} : Theorem φ → Derives Γ φ
  | mp {φ ψ : Formula Atom} : Derives Γ (.imp φ ψ) → Derives Γ φ → Derives Γ ψ

/-- Every axiom is true at every pointed model. -/
theorem axiom_valid {φ : Formula Atom} (h : IsAxiom φ) (M : Model Atom) (w : M.W) :
    sat M w φ := by
  cases h with
  | k1 => exact fun hφ _ => hφ
  | k2 => exact fun h1 h2 h3 => h1 h3 (h2 h3)
  | dne => exact fun h => Classical.byContradiction fun hn => h hn
  | negIntro => exact fun h => h
  | negElim => exact fun h => h
  | andIntro => exact fun a b => ⟨a, b⟩
  | andElimL => exact fun h => h.1
  | andElimR => exact fun h => h.2
  | orIntroL => exact Or.inl
  | orIntroR => exact Or.inr
  | orElim => exact fun f g h => h.elim f g
  | K => exact fun hImp hφ v hv => hImp v hv (hφ v hv)
  | D =>
    intro hO hOn
    obtain ⟨v, hv⟩ := M.serial w
    exact hOn v hv (hO v hv)

/-- Every theorem is valid. -/
theorem theorem_valid {φ : Formula Atom} (h : Theorem φ) :
    ∀ (M : Model Atom) (w : M.W), sat M w φ := by
  induction h with
  | ax hax => exact axiom_valid hax
  | mp _ _ ih₁ ih₂ => exact fun M w => ih₁ M w (ih₂ M w)
  | nec _ ih => exact fun M _ v _ => ih M v

/-- **Soundness.** Whatever is derivable from `Γ` is a semantic consequence of `Γ`. -/
theorem derives_sound {Γ : Theory (Formula Atom)} {φ : Formula Atom} (h : Derives Γ φ) :
    Γ ⊨ φ := by
  induction h with
  | premise hφ => exact fun _ _ hΓ => hΓ _ hφ
  | thm ht => exact fun M w _ => theorem_valid ht M w
  | mp _ _ ih₁ ih₂ => exact fun M w hΓ => ih₁ M w hΓ (ih₂ M w hΓ)

/-- **Hume's law for derivations.** No derivation leads from satisfiable descriptive premises to
a normative conclusion. -/
theorem no_derivation {Γ : Theory (Formula Atom)} {φ : Formula Atom}
    (hΓ : ∀ γ ∈ Γ, γ.Descriptive) (hsat : HumesLaw.Satisfiable Γ) (hφ : Normative φ) :
    ¬ Derives Γ φ :=
  fun hd => humes_law hΓ hsat hφ (derives_sound hd)

/-- **The local form for derivations.** If descriptive premises derive `φ`, then at every model
of the premises the facts settle `φ`. -/
theorem derivation_idle {Γ : Theory (Formula Atom)} {φ : Formula Atom}
    (hΓ : ∀ γ ∈ Γ, γ.Descriptive) (hd : Derives Γ φ)
    {M : Model Atom} {w : M.W} (hMw : ∀ γ ∈ Γ, sat M w γ) :
    Settled (SDLInstance.claim φ) ⟨M, w⟩ :=
  SDLInstance.local_humes_law hΓ (derives_sound hd) hMw

/-- Sanity check: Prior's inference is derivable (by ∨-introduction). The proof system is not
trivially weak, and the derivation lands in Bin 2 like the semantic one. -/
theorem prior_derivable (p q : Atom) : Derives {.atom p} (priorSentence p q) :=
  .mp (.thm (.ax (.orIntroL _ _))) (.premise rfl)

/-- Sanity check: `O q` is not derivable from `{p}` (by `no_derivation` and
`ought_atom_normative`). -/
theorem ought_not_derivable (p q : Atom) : ¬ Derives {.atom p} (.ought (.atom q)) :=
  no_derivation (Theory.forall_mem_singleton.mpr trivial)
    ⟨allTrue, (), Theory.forall_mem_singleton.mpr trivial⟩ (ought_atom_normative q)

end HumesLaw.ProofSystem
