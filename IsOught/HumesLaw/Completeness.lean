/-
Copyright (c) 2026. Released under the MIT license.
-/
import HumesLaw.ProofSystem

/-!
# Completeness of the proof system

The Hilbert system of `HumesLaw.ProofSystem` (classical propositional axioms, K, D, modus ponens,
necessitation for theorems) is **strongly complete** for SDL: whatever follows from a set of
premises can be derived from it (`completeness`). Together with soundness, derivability and
consequence coincide (`derives_iff_entails`), and a premise set is syntactically consistent (no
derivation of `⊥`) exactly when it is satisfiable (`consistent_iff_satisfiable`). Hume's law for
derivations then holds with syntactic consistency (`no_derivation_of_consistent`).

The proof is the canonical-model construction for KD:

* derived rules of the Hilbert system, including the deduction theorem (`deduction`);
* **Lindenbaum's lemma** (`lindenbaum`): every consistent set extends to a maximal consistent
  one. Without Mathlib there is no Zorn's lemma, so the proof builds the *tower* of sets
  obtained from the premises by adding one formula at a time and by taking unions, shows that
  the tower is a chain (`tower_total`), and takes its union;
* the **canonical model** (`canonical`): its worlds are the maximal consistent sets, `N` is an
  ideal alternative of `M` when `N` contains every `φ` with `O φ ∈ M`, and seriality comes from
  axiom D (`boxed_consistent`);
* the **truth lemma** (`truth_lemma`): a formula is true at a maximal consistent set iff it
  belongs to it.
-/

namespace HumesLaw.ProofSystem

open HumesLaw

variable {Atom : Type}

/-! ## Derived rules -/

/-- `⊢ φ → φ`. -/
theorem thm_id (φ : Formula Atom) : Theorem (.imp φ φ) :=
  .mp (.mp (.ax (.k2 φ (.imp φ φ) φ)) (.ax (.k1 φ (.imp φ φ)))) (.ax (.k1 φ φ))

/-- `⊢ ¬ ⊥`. -/
theorem thm_not_bot : Theorem (.neg .bot : Formula Atom) :=
  .mp (.ax (.negIntro .bot)) (thm_id .bot)

/-- `A ⊆ B`, for premise sets. -/
def Sub (A B : Theory (Formula Atom)) : Prop := ∀ φ, A φ → B φ

/-- More premises derive more. -/
theorem derives_mono {Γ Δ : Theory (Formula Atom)} (hsub : Sub Γ Δ) {φ : Formula Atom}
    (h : Derives Γ φ) : Derives Δ φ := by
  induction h with
  | premise hφ => exact .premise (hsub _ hφ)
  | thm ht => exact .thm ht
  | mp _ _ ih₁ ih₂ => exact .mp ih₁ ih₂

/-- **Deduction theorem.** -/
theorem deduction {Γ : Theory (Formula Atom)} {φ ψ : Formula Atom}
    (h : Derives (insert φ Γ) ψ) : Derives Γ (.imp φ ψ) := by
  induction h with
  | premise hψ =>
    rcases hψ with rfl | hψ
    · exact .thm (thm_id _)
    · exact .mp (.thm (.ax (.k1 _ _))) (.premise hψ)
  | thm ht => exact .mp (.thm (.ax (.k1 _ _))) (.thm ht)
  | mp _ _ ih₁ ih₂ => exact .mp (.mp (.thm (.ax (.k2 _ _ _))) ih₁) ih₂

/-- From `⊥`, anything. -/
theorem bot_elim {Γ : Theory (Formula Atom)} (ψ : Formula Atom) (h : Derives Γ .bot) :
    Derives Γ ψ :=
  .mp (.thm (.ax (.dne ψ))) (.mp (.thm (.ax (.k1 .bot (.imp ψ .bot)))) h)

/-- From `φ` and `¬ φ`, `⊥`. -/
theorem neg_elim {Γ : Theory (Formula Atom)} {φ : Formula Atom} (hn : Derives Γ (.neg φ))
    (h : Derives Γ φ) : Derives Γ .bot :=
  .mp (.mp (.thm (.ax (.negElim φ))) hn) h

/-- If `φ` leads to `⊥`, then `¬ φ`. -/
theorem neg_intro {Γ : Theory (Formula Atom)} {φ : Formula Atom}
    (h : Derives (insert φ Γ) .bot) : Derives Γ (.neg φ) :=
  .mp (.thm (.ax (.negIntro φ))) (deduction h)

/-- If `¬ φ` leads to `⊥`, then `φ`. -/
theorem by_contra {Γ : Theory (Formula Atom)} {φ : Formula Atom}
    (h : Derives (insert (.neg φ) Γ) .bot) : Derives Γ φ := by
  have h₁ : Derives Γ (.imp (.neg φ) .bot) := deduction h
  have h₂ : Derives (insert (.imp φ .bot) Γ) .bot :=
    .mp (derives_mono (fun _ hx => Or.inr hx) h₁)
      (.mp (.thm (.ax (.negIntro φ))) (.premise (Or.inl rfl)))
  exact .mp (.thm (.ax (.dne φ))) (deduction h₂)

/-! ## Consistency and maximal consistent sets -/

/-- A premise set is *consistent* if `⊥` cannot be derived from it. -/
def Consistent (Γ : Theory (Formula Atom)) : Prop := ¬ Derives Γ .bot

/-- A *maximal consistent* set: consistent, and adding any formula not in it makes it
inconsistent. -/
def MaxCons (M : Theory (Formula Atom)) : Prop :=
  Consistent M ∧ ∀ φ, ¬ M φ → ¬ Consistent (insert φ M)

section MaxCons

variable {M : Theory (Formula Atom)} (hM : MaxCons M)
include hM

theorem MaxCons.closed {φ : Formula Atom} (h : Derives M φ) : M φ := by
  apply Classical.byContradiction
  intro hφ
  apply hM.1
  have hd : Derives (insert φ M) .bot := Classical.byContradiction (hM.2 φ hφ)
  exact .mp (deduction hd) h

theorem MaxCons.not_bot : ¬ M .bot :=
  fun h => hM.1 (.premise h)

theorem MaxCons.neg {φ : Formula Atom} : M (.neg φ) ↔ ¬ M φ := by
  constructor
  · intro hn h
    exact hM.1 (neg_elim (.premise hn) (.premise h))
  · intro h
    exact hM.closed (neg_intro (Classical.byContradiction (hM.2 φ h)))

theorem MaxCons.and {φ ψ : Formula Atom} : M (.and φ ψ) ↔ M φ ∧ M ψ := by
  constructor
  · intro h
    exact ⟨hM.closed (.mp (.thm (.ax (.andElimL φ ψ))) (.premise h)),
      hM.closed (.mp (.thm (.ax (.andElimR φ ψ))) (.premise h))⟩
  · rintro ⟨h₁, h₂⟩
    exact hM.closed (.mp (.mp (.thm (.ax (.andIntro φ ψ))) (.premise h₁)) (.premise h₂))

theorem MaxCons.or {φ ψ : Formula Atom} : M (.or φ ψ) ↔ M φ ∨ M ψ := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro hno
    have hφ : M (.neg φ) := (hM.neg).mpr fun hφ => hno (Or.inl hφ)
    have hψ : M (.neg ψ) := (hM.neg).mpr fun hψ => hno (Or.inr hψ)
    apply hM.1
    have hφ' : Derives M (.imp φ .bot) := .mp (.thm (.ax (.negElim φ))) (.premise hφ)
    have hψ' : Derives M (.imp ψ .bot) := .mp (.thm (.ax (.negElim ψ))) (.premise hψ)
    exact .mp (.mp (.mp (.thm (.ax (.orElim φ ψ .bot))) hφ') hψ') (.premise h)
  · rintro (h | h)
    · exact hM.closed (.mp (.thm (.ax (.orIntroL φ ψ))) (.premise h))
    · exact hM.closed (.mp (.thm (.ax (.orIntroR φ ψ))) (.premise h))

theorem MaxCons.imp {φ ψ : Formula Atom} : M (.imp φ ψ) ↔ (M φ → M ψ) := by
  constructor
  · intro h hφ
    exact hM.closed (.mp (.premise h) (.premise hφ))
  · intro h
    by_cases hφ : M φ
    · exact hM.closed (.mp (.thm (.ax (.k1 ψ φ))) (.premise (h hφ)))
    · have hn : M (.neg φ) := (hM.neg).mpr hφ
      apply hM.closed
      apply deduction
      exact bot_elim ψ (neg_elim (.premise (Or.inr hn)) (.premise (Or.inl rfl)))

end MaxCons

/-! ## Lindenbaum's lemma -/

open Classical in
/-- Add one formula that keeps the set consistent, if there is one. -/
noncomputable def extendOne (S : Theory (Formula Atom)) : Theory (Formula Atom) :=
  if h : ∃ φ, ¬ S φ ∧ Consistent (insert φ S) then insert (Classical.choose h) S else S

theorem extendOne_spec {S : Theory (Formula Atom)} (h : ∃ φ, ¬ S φ ∧ Consistent (insert φ S)) :
    ∃ ψ, ¬ S ψ ∧ Consistent (insert ψ S) ∧ extendOne S = insert ψ S := by
  refine ⟨Classical.choose h, (Classical.choose_spec h).1, (Classical.choose_spec h).2, ?_⟩
  unfold extendOne
  split
  · rfl
  · contradiction

theorem extendOne_cases (S : Theory (Formula Atom)) :
    extendOne S = S ∨ ∃ ψ, ¬ S ψ ∧ Consistent (insert ψ S) ∧ extendOne S = insert ψ S := by
  by_cases h : ∃ φ, ¬ S φ ∧ Consistent (insert φ S)
  · exact Or.inr (extendOne_spec h)
  · left
    unfold extendOne
    split
    · contradiction
    · rfl

theorem sub_extendOne (S : Theory (Formula Atom)) : Sub S (extendOne S) := by
  rcases extendOne_cases S with he | ⟨ψ, _, _, he⟩
  · rw [he]
    exact fun _ h => h
  · rw [he]
    exact fun _ h => Or.inr h

/-- The premises `Γ` together with every member of a family `𝒞` of sets. -/
def supOf (Γ : Theory (Formula Atom)) (𝒞 : Theory (Formula Atom) → Prop) :
    Theory (Formula Atom) :=
  fun φ => Γ φ ∨ ∃ S, 𝒞 S ∧ S φ

/-- The *tower* over `Γ`: the smallest family of sets closed under adding one formula
(`extendOne`) and under unions of subfamilies (together with `Γ`). -/
inductive Tower (Γ : Theory (Formula Atom)) : Theory (Formula Atom) → Prop
  | extend {S : Theory (Formula Atom)} : Tower Γ S → Tower Γ (extendOne S)
  | sup (𝒞 : Theory (Formula Atom) → Prop) : (∀ S, 𝒞 S → Tower Γ S) → Tower Γ (supOf Γ 𝒞)

theorem Tower.base_sub {Γ S : Theory (Formula Atom)} (h : Tower Γ S) : Sub Γ S := by
  induction h with
  | extend _ ih => exact fun φ hφ => sub_extendOne _ φ (ih φ hφ)
  | sup _ _ _ => exact fun _ hφ => Or.inl hφ

/-- Every tower member `A` lies below a member `C` that is comparable with all members, or above
`extendOne C`. -/
theorem tower_below_or_above {Γ C : Theory (Formula Atom)} (hC : Tower Γ C)
    (hcomp : ∀ A, Tower Γ A → Sub A C ∨ Sub C A) :
    ∀ A, Tower Γ A → Sub A C ∨ Sub (extendOne C) A := by
  intro A hA
  induction hA with
  | @extend S hS ih =>
    rcases ih with h | h
    · by_cases hCS : Sub C S
      · have hSC : S = C := funext fun φ => propext ⟨h φ, hCS φ⟩
        subst hSC
        exact Or.inr fun _ hφ => hφ
      · rcases hcomp (extendOne S) (Tower.extend hS) with h' | h'
        · exact Or.inl h'
        · rcases extendOne_cases S with he | ⟨ψ, _, _, he⟩
          · rw [he] at h'
            exact absurd h' hCS
          · left
            rw [he] at h' ⊢
            have hψC : C ψ := by
              apply Classical.byContradiction
              intro hnψ
              apply hCS
              intro χ hχ
              rcases h' χ hχ with rfl | hχS
              · exact absurd hχ hnψ
              · exact hχS
            intro φ hφ
            rcases hφ with rfl | hφ
            · exact hψC
            · exact h φ hφ
    · exact Or.inr fun φ hφ => sub_extendOne S φ (h φ hφ)
  | sup 𝒞 _ ih =>
    by_cases hall : ∀ S, 𝒞 S → Sub S C
    · left
      intro φ hφ
      rcases hφ with hΓ | ⟨S, hS, hSφ⟩
      · exact hC.base_sub φ hΓ
      · exact hall S hS φ hSφ
    · right
      have ⟨S, hS, hnot⟩ : ∃ S, 𝒞 S ∧ ¬ Sub S C :=
        Classical.byContradiction fun hno =>
          hall fun S hS => Classical.byContradiction fun hn => hno ⟨S, hS, hn⟩
      rcases ih S hS with h | h
      · exact absurd h hnot
      · exact fun φ hφ => Or.inr ⟨S, hS, h φ hφ⟩

/-- **The tower is a chain.** Any two of its members are comparable. -/
theorem tower_total {Γ : Theory (Formula Atom)} :
    ∀ C, Tower Γ C → ∀ A, Tower Γ A → Sub A C ∨ Sub C A := by
  intro C hC
  induction hC with
  | @extend S hS ih =>
    intro A hA
    rcases tower_below_or_above hS ih A hA with h | h
    · exact Or.inl fun φ hφ => sub_extendOne S φ (h φ hφ)
    · exact Or.inr h
  | sup 𝒞 _ ih =>
    intro A hA
    by_cases hex : ∃ S, 𝒞 S ∧ Sub A S
    · obtain ⟨S, hS, hAS⟩ := hex
      exact Or.inl fun φ hφ => Or.inr ⟨S, hS, hAS φ hφ⟩
    · right
      intro φ hφ
      rcases hφ with hΓ | ⟨S, hS, hSφ⟩
      · exact hA.base_sub φ hΓ
      · rcases ih S hS A hA with h | h
        · exact absurd ⟨S, hS, h⟩ hex
        · exact h φ hSφ

/-- A derivation from the union of a chain uses only one member of the chain (or the base). -/
theorem derives_supOf {Γ : Theory (Formula Atom)} {𝒞 : Theory (Formula Atom) → Prop}
    (hchain : ∀ A B, 𝒞 A → 𝒞 B → Sub A B ∨ Sub B A) (hbase : ∀ S, 𝒞 S → Sub Γ S)
    {φ : Formula Atom} (h : Derives (supOf Γ 𝒞) φ) :
    Derives Γ φ ∨ ∃ S, 𝒞 S ∧ Derives S φ := by
  induction h with
  | premise hφ =>
    rcases hφ with hΓ | ⟨S, hS, hSφ⟩
    · exact Or.inl (.premise hΓ)
    · exact Or.inr ⟨S, hS, .premise hSφ⟩
  | thm ht => exact Or.inl (.thm ht)
  | mp _ _ ih₁ ih₂ =>
    rcases ih₁ with h₁ | ⟨S₁, hS₁, h₁⟩ <;> rcases ih₂ with h₂ | ⟨S₂, hS₂, h₂⟩
    · exact Or.inl (.mp h₁ h₂)
    · exact Or.inr ⟨S₂, hS₂, .mp (derives_mono (hbase S₂ hS₂) h₁) h₂⟩
    · exact Or.inr ⟨S₁, hS₁, .mp h₁ (derives_mono (hbase S₁ hS₁) h₂)⟩
    · rcases hchain S₁ S₂ hS₁ hS₂ with h12 | h21
      · exact Or.inr ⟨S₂, hS₂, .mp (derives_mono h12 h₁) h₂⟩
      · exact Or.inr ⟨S₁, hS₁, .mp h₁ (derives_mono h21 h₂)⟩

/-- Every member of the tower over a consistent set is consistent. -/
theorem tower_consistent {Γ : Theory (Formula Atom)} (hΓ : Consistent Γ)
    {S : Theory (Formula Atom)} (hS : Tower Γ S) : Consistent S := by
  induction hS with
  | @extend S _ ih =>
    rcases extendOne_cases S with he | ⟨ψ, _, hc, he⟩
    · rw [he]
      exact ih
    · rw [he]
      exact hc
  | sup 𝒞 h𝒞 ih =>
    intro hd
    rcases derives_supOf (fun A B hA hB => tower_total B (h𝒞 B hB) A (h𝒞 A hA))
        (fun S hS => (h𝒞 S hS).base_sub) hd with h | ⟨S, hS, h⟩
    · exact hΓ h
    · exact ih S hS h

/-- **Lindenbaum's lemma.** Every consistent set of premises is contained in a maximal
consistent set. -/
theorem lindenbaum {Γ : Theory (Formula Atom)} (hΓ : Consistent Γ) :
    ∃ M, Sub Γ M ∧ MaxCons M := by
  have hM : Tower Γ (supOf Γ (Tower Γ)) := Tower.sup (Tower Γ) fun _ h => h
  refine ⟨supOf Γ (Tower Γ), fun _ h => Or.inl h, tower_consistent hΓ hM, ?_⟩
  intro φ hφ hcons
  obtain ⟨ψ, hψ, _, he⟩ := extendOne_spec ⟨φ, hφ, hcons⟩
  apply hψ
  have hmem : extendOne (supOf Γ (Tower Γ)) ψ := by
    rw [he]
    exact Or.inl rfl
  exact Or.inr ⟨_, Tower.extend hM, hmem⟩

/-! ## The canonical model -/

/-- What a set says ought to be: every `φ` with `O φ` in it. -/
def boxed (M : Theory (Formula Atom)) : Theory (Formula Atom) := fun φ => M (.ought φ)

/-- Whatever follows from what a maximal consistent set says ought to be, it says ought to
be. -/
theorem derives_boxed {M : Theory (Formula Atom)} (hM : MaxCons M) {ψ : Formula Atom}
    (h : Derives (boxed M) ψ) : M (.ought ψ) := by
  induction h with
  | premise hψ => exact hψ
  | thm ht => exact hM.closed (.thm (.nec ht))
  | @mp φ ψ _ _ ih₁ ih₂ =>
    exact hM.closed (.mp (.mp (.thm (.ax (.K φ ψ))) (.premise ih₁)) (.premise ih₂))

/-- **Axiom D makes the canonical model serial.** What a maximal consistent set says ought to be
is consistent. -/
theorem boxed_consistent {M : Theory (Formula Atom)} (hM : MaxCons M) :
    Consistent (boxed M) := by
  intro hd
  have hObot : M (.ought .bot) := derives_boxed hM hd
  have hOnbot : M (.ought (.neg .bot)) := hM.closed (.thm (.nec thm_not_bot))
  exact hM.1 (neg_elim (.mp (.thm (.ax (.D .bot))) (.premise hObot)) (.premise hOnbot))

/-- The canonical model of SDL. Its worlds are the maximal consistent sets; `N` is an ideal
alternative of `M` when `N` contains everything `M` says ought to be; an atom is true at `M`
when it belongs to `M`. -/
noncomputable def canonical : Model Atom where
  W      := {M : Theory (Formula Atom) // MaxCons M}
  R      := fun M N => Sub (boxed M.1) N.1
  val    := fun M a => M.1 (.atom a)
  serial := fun M => by
    obtain ⟨N, hsub, hN⟩ := lindenbaum (boxed_consistent M.2)
    exact ⟨⟨N, hN⟩, hsub⟩

/-- If a maximal consistent set does not say that `φ` ought to be, some ideal alternative
lacks `φ`. -/
theorem exists_alternative {M : Theory (Formula Atom)} (hM : MaxCons M) {φ : Formula Atom}
    (h : ¬ M (.ought φ)) : ∃ N, MaxCons N ∧ Sub (boxed M) N ∧ ¬ N φ := by
  have hcons : Consistent (insert (.neg φ) (boxed M)) :=
    fun hd => h (derives_boxed hM (by_contra hd))
  obtain ⟨N, hsub, hN⟩ := lindenbaum hcons
  exact ⟨N, hN, fun ψ hψ => hsub ψ (Or.inr hψ), (hN.neg).mp (hsub _ (Or.inl rfl))⟩

/-- **Truth lemma.** A formula is true at a world of the canonical model iff it belongs to it. -/
theorem truth_lemma (φ : Formula Atom) (M : (canonical (Atom := Atom)).W) :
    sat canonical M φ ↔ M.1 φ := by
  induction φ generalizing M with
  | atom _ => exact Iff.rfl
  | bot => exact ⟨False.elim, M.2.not_bot⟩
  | neg φ ih => exact (not_congr (ih M)).trans (M.2.neg).symm
  | and φ ψ ihφ ihψ => exact (and_congr (ihφ M) (ihψ M)).trans (M.2.and).symm
  | or φ ψ ihφ ihψ => exact (or_congr (ihφ M) (ihψ M)).trans (M.2.or).symm
  | imp φ ψ ihφ ihψ => exact (imp_congr (ihφ M) (ihψ M)).trans (M.2.imp).symm
  | ought φ ih =>
    constructor
    · intro h
      apply Classical.byContradiction
      intro hn
      obtain ⟨N, hN, hsub, hNφ⟩ := exists_alternative M.2 hn
      exact hNφ ((ih ⟨N, hN⟩).mp (h ⟨N, hN⟩ hsub))
    · intro h N hR
      exact (ih N).mpr (hR φ h)

/-! ## Completeness -/

/-- **Consistent sets are satisfiable.** -/
theorem satisfiable_of_consistent {Γ : Theory (Formula Atom)} (h : Consistent Γ) :
    HumesLaw.Satisfiable Γ := by
  obtain ⟨M, hsub, hM⟩ := lindenbaum h
  exact ⟨canonical, ⟨M, hM⟩, fun γ hγ => (truth_lemma γ ⟨M, hM⟩).mpr (hsub γ hγ)⟩

/-- **Strong completeness.** Whatever follows from a set of premises can be derived from it. -/
theorem completeness {Γ : Theory (Formula Atom)} {φ : Formula Atom} (h : Γ ⊨ φ) :
    Derives Γ φ := by
  apply by_contra
  apply Classical.byContradiction
  intro hd
  obtain ⟨M, w, hMw⟩ := satisfiable_of_consistent hd
  exact hMw _ (Or.inl rfl) (h M w fun γ hγ => hMw γ (Or.inr hγ))

/-- **Derivability is consequence.** -/
theorem derives_iff_entails {Γ : Theory (Formula Atom)} {φ : Formula Atom} :
    Derives Γ φ ↔ Γ ⊨ φ :=
  ⟨derives_sound, completeness⟩

/-- **Consistent means satisfiable.** No derivation of `⊥` from `Γ` exists iff some pointed model
makes all of `Γ` true. -/
theorem consistent_iff_satisfiable {Γ : Theory (Formula Atom)} :
    ¬ Derives Γ .bot ↔ HumesLaw.Satisfiable Γ := by
  constructor
  · exact satisfiable_of_consistent
  · rintro ⟨M, w, hMw⟩ hd
    exact derives_sound hd M w hMw

/-- **Hume's law for derivations, with syntactic consistency.** No derivation leads from
descriptive premises from which `⊥` cannot be derived to a normative conclusion. -/
theorem no_derivation_of_consistent {Γ : Theory (Formula Atom)} {φ : Formula Atom}
    (hΓ : ∀ γ ∈ Γ, γ.Descriptive) (hcons : ¬ Derives Γ .bot) (hφ : Normative φ) :
    ¬ Derives Γ φ :=
  no_derivation hΓ (consistent_iff_satisfiable.mp hcons) hφ

end HumesLaw.ProofSystem
