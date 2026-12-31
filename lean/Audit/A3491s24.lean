import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3491s24

def intSumset (A B : Finset ℤ) : Finset ℤ :=
  (A.product B).image (fun p => p.1 + p.2)

def isArithmeticProgressionIn (S : Finset ℤ) (l : ℕ) : Prop :=
  ∃ x d : ℤ, d ≠ 0 ∧ ∀ i : ℕ, i < l → x + (i : ℤ) * d ∈ S

def claim_1 : Prop :=
  ∀ (c1 c2 : ℝ),
    0 < c1 →
    0 < c2 →
    ∃ c : ℝ,
      0 < c ∧
      ∀ (N : ℕ) (A B : Finset ℤ) (α : ℝ),
        1 ≤ N →
        0 < α →
        α < 1 →
        (∀ x ∈ A, (1 : ℤ) ≤ x ∧ x ≤ (N : ℤ)) →
        (∀ x ∈ B, (1 : ℤ) ≤ x ∧ x ≤ (N : ℤ)) →
        c1 * α * (N : ℝ) ≤ (A.card : ℝ) →
        (A.card : ℝ) ≤ (B.card : ℝ) →
        (B.card : ℝ) ≤ c2 * α * (N : ℝ) →
        ∃ l : ℕ,
          (l : ℝ) ≥
            Real.exp
              (c * (Real.sqrt α / Real.log (1 / α)) *
                Real.sqrt (Real.log (N : ℝ))) ∧
          isArithmeticProgressionIn (intSumset A B) l

end Audit.A3491s24
