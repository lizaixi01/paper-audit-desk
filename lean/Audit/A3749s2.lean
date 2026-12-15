import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3749s2

noncomputable def sumsetF {F : Type*} [Add F] (A B : Set F) : Set F :=
  {x | ∃ a ∈ A, ∃ b ∈ B, a + b = x}

noncomputable def diffsetF {F : Type*} [Sub F] (A B : Set F) : Set F :=
  {x | ∃ a ∈ A, ∃ b ∈ B, a - b = x}

noncomputable def prodsetF {F : Type*} [Mul F] (A B : Set F) : Set F :=
  {x | ∃ a ∈ A, ∃ b ∈ B, a * b = x}

noncomputable def essentiallyContained {F : Type*} [Add F]
    (K : ℝ) (X Y : Set F) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ Z : Set F,
    (Z.ncard : ℝ) ≤ C * K ^ C ∧ X ⊆ sumsetF Z Y

def claim_1 : Prop :=
  ∀ C₀ : ℝ, 0 < C₀ →
    ∀ (q : ℕ) [Fact q.Prime] (K : ℝ), 1 ≤ K →
      ∀ (A B : Set (ZMod q)), A.Nonempty →
        (1 : ZMod q) ∈ A →
        ((prodsetF A A).ncard : ℝ) ≤ K * (A.ncard : ℝ) →
        ((diffsetF (prodsetF A A) (prodsetF A A)).ncard : ℝ) ≤
          K * (A.ncard : ℝ) →
        (((sumsetF A B).ncard : ℝ) ≤
            C₀ * K ^ C₀ * (A.ncard : ℝ) ∨
          ((diffsetF A B).ncard : ℝ) ≤
            C₀ * K ^ C₀ * (A.ncard : ℝ)) →
        essentiallyContained K B (diffsetF A A)

end Audit.A3749s2
