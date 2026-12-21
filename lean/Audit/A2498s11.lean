import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2498s11

open Classical

noncomputable def vecSupport {F : Type} [Zero F] {n : ℕ} (v : Fin n → F) : Finset (Fin n) :=
  Finset.univ.filter (fun i => v i ≠ 0)

noncomputable def hammingWt {F : Type} [Zero F] {n : ℕ} (v : Fin n → F) : ℕ :=
  (vecSupport v).card

def isMinimalCode {F : Type} [Semiring F] {n : ℕ}
    (C : Submodule F (Fin n → F)) : Prop :=
  ∀ u ∈ C, ∀ v ∈ C, vecSupport v ⊆ vecSupport u → ∃ a : F, v = a • u

def claim_1 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] (n : ℕ) (C : Submodule F (Fin n → F)),
    isMinimalCode C ↔
      ∀ a ∈ C, ∀ b ∈ C, (∀ c₁ c₂ : F, c₁ • a + c₂ • b = 0 → c₁ = 0 ∧ c₂ = 0) →
        (∑ c ∈ Finset.univ.filter (fun c : F => c ≠ 0), (hammingWt (a + c • b) : ℤ)) ≠
          ((Fintype.card F : ℤ) - 1) * (hammingWt a : ℤ) - (hammingWt b : ℤ)

end Audit.A2498s11
