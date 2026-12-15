import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3804s7

noncomputable def dsub {F : Type} [Field F] {N : ℕ}
    (A B : Submodule F (Fin N → F)) : ℕ :=
  Module.finrank F ↥(A ⊔ B) - Module.finrank F ↥(A ⊓ B)

noncomputable def Dcode {F : Type} [Field F] {N : ℕ}
    (C : Set (Submodule F (Fin N → F))) : ℕ :=
  sInf {n : ℕ | ∃ X ∈ C, ∃ Y ∈ C, X ≠ Y ∧ dsub X Y = n}

noncomputable def rate {F : Type} [Field F] [Fintype F] {N : ℕ}
    (C : Set (Submodule F (Fin N → F))) (ℓ : ℕ) : ℝ :=
  Real.logb (Fintype.card F : ℝ) (Set.ncard C : ℝ) / ((N : ℝ) * (ℓ : ℝ))

def claim_1 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F], 2 ≤ Fintype.card F →
    ∀ ε : ℝ, 0 < ε →
      ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
        ∀ ℓ : ℕ, 0 < ℓ → ℓ ≤ N →
          (∀ C : Set (Submodule F (Fin N → F)), C.Nonempty →
            (∀ V ∈ C, Module.finrank F ↥V = ℓ) →
              let δC : ℝ := (Dcode C : ℝ) / (2 * (ℓ : ℝ))
              let lam : ℝ := (ℓ : ℝ) / (N : ℝ)
              rate C ℓ ≤ (1 - δC / 2) * (1 - lam * (1 + δC / 2)) + ε) ∧
          (∀ δ : ℝ, 0 ≤ δ → δ ≤ 1 →
            ∃ C' : Set (Submodule F (Fin N → F)), C'.Nonempty ∧
              (∀ V ∈ C', Module.finrank F ↥V = ℓ) ∧
              (Dcode C' : ℝ) / (2 * (ℓ : ℝ)) = δ ∧
              let lam : ℝ := (ℓ : ℝ) / (N : ℝ)
              (1 - δ) * (1 - lam * (δ + 1)) - ε ≤ rate C' ℓ)

end Audit.A3804s7
