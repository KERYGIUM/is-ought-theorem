/-
Copyright (c) 2026. Released under the MIT license.
-/

/-!
# Theories: sets of premises

A *theory* is a set of sentences or claims, used as a set of premises. It need not be closed
under consequence. Sets are represented as predicates so that the project does not depend on
Mathlib's `Set`. The instances below give the usual notation: `φ ∈ Γ`, `{φ}`, `{φ, ψ}`
(`insert`), `Γ ∪ Δ` and `∅`.

The type is universe-polymorphic. The abstract barrier theorem (`HumesLaw.Barrier.Core`) uses
theories of *claims* about situations, and for the SDL instance those live in `Type 1`.
-/

namespace HumesLaw

universe u v

/-- A *theory*: a set of premises, represented as a predicate. -/
def Theory (F : Type u) : Type u := F → Prop

namespace Theory

variable {F : Type u} {G : Type v}

instance : Membership F (Theory F) := ⟨fun Γ φ => Γ φ⟩

/-- `{φ}` is the one-premise theory containing just `φ`. -/
instance : Singleton F (Theory F) := ⟨fun φ ψ => ψ = φ⟩

/-- `insert φ Γ` adds the premise `φ` to `Γ`. With `Singleton`, it gives the notation
`{φ, ψ}`. -/
instance : Insert F (Theory F) := ⟨fun φ Γ ψ => ψ = φ ∨ Γ ψ⟩

/-- `Γ ∪ Δ`: the premises of `Γ` together with those of `Δ`. -/
instance : Union (Theory F) := ⟨fun Γ Δ ψ => Γ ψ ∨ Δ ψ⟩

/-- The empty theory: no premises. -/
instance : EmptyCollection (Theory F) := ⟨fun _ => False⟩

/-- The image of a theory under a map, e.g. from formulas to the claims they express. -/
def image (f : F → G) (Γ : Theory F) : Theory G := fun ψ => ∃ φ, Γ φ ∧ ψ = f φ

theorem mem_singleton {φ ψ : F} : ψ ∈ ({φ} : Theory F) ↔ ψ = φ := Iff.rfl

theorem mem_insert {φ ψ : F} {Γ : Theory F} : ψ ∈ insert φ Γ ↔ ψ = φ ∨ ψ ∈ Γ := Iff.rfl

theorem mem_union {ψ : F} {Γ Δ : Theory F} : ψ ∈ Γ ∪ Δ ↔ ψ ∈ Γ ∨ ψ ∈ Δ := Iff.rfl

theorem not_mem_empty {ψ : F} : ¬ ψ ∈ (∅ : Theory F) := fun h => h

theorem mem_image {f : F → G} {Γ : Theory F} {ψ : G} :
    ψ ∈ image f Γ ↔ ∃ φ, φ ∈ Γ ∧ ψ = f φ := Iff.rfl

/-- Every member of `image f Γ` has the property `P` iff `P ∘ f` holds on `Γ`. -/
theorem forall_mem_image {f : F → G} {Γ : Theory F} {P : G → Prop} :
    (∀ ψ ∈ image f Γ, P ψ) ↔ ∀ φ ∈ Γ, P (f φ) := by
  constructor
  · intro h φ hφ
    exact h (f φ) ⟨φ, hφ, rfl⟩
  · intro h ψ hψ
    obtain ⟨φ, hφ, rfl⟩ := hψ
    exact h φ hφ

/-- Every member of `{φ}` has the property `P` iff `φ` does. -/
theorem forall_mem_singleton {φ : F} {P : F → Prop} :
    (∀ ψ ∈ ({φ} : Theory F), P ψ) ↔ P φ := by
  constructor
  · intro h
    exact h φ rfl
  · intro h ψ hψ
    rw [mem_singleton] at hψ
    subst hψ
    exact h

/-- Every member of `insert φ Γ` has the property `P` iff `φ` and every member of `Γ` do. -/
theorem forall_mem_insert {φ : F} {Γ : Theory F} {P : F → Prop} :
    (∀ ψ ∈ insert φ Γ, P ψ) ↔ P φ ∧ ∀ ψ ∈ Γ, P ψ := by
  constructor
  · intro h
    exact ⟨h φ (Or.inl rfl), fun ψ hψ => h ψ (Or.inr hψ)⟩
  · rintro ⟨hφ, hΓ⟩ ψ (rfl | hψ)
    · exact hφ
    · exact hΓ ψ hψ

/-- Every member of `Γ ∪ Δ` has the property `P` iff every member of `Γ` and of `Δ` does. -/
theorem forall_mem_union {Γ Δ : Theory F} {P : F → Prop} :
    (∀ ψ ∈ Γ ∪ Δ, P ψ) ↔ (∀ ψ ∈ Γ, P ψ) ∧ (∀ ψ ∈ Δ, P ψ) := by
  constructor
  · intro h
    exact ⟨fun ψ hψ => h ψ (Or.inl hψ), fun ψ hψ => h ψ (Or.inr hψ)⟩
  · rintro ⟨hΓ, hΔ⟩ ψ (hψ | hψ)
    · exact hΓ ψ hψ
    · exact hΔ ψ hψ

end Theory

end HumesLaw
