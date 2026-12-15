import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3394s3

noncomputable def paperCircle {K : Type*} [Field K] (q : ℕ) : Set K :=
  {x | x ^ (q + 1) = 1}

noncomputable def paperQuadraticValue {K : Type*} [Field K]
    (q : ℕ) (b x : K) : K :=
  x ^ 2 + b * x + 1 / b ^ (q - 1)

noncomputable def paperThetaValue {K : Type*} [Field K]
    (q : ℕ) (b : K) : K :=
  (b ^ (q + 1) - 4) / b ^ (q + 1)

noncomputable def claim_1 : Prop :=
  ∀ (p m q n : ℕ) (L K : Type*)
    [Field L] [Field K] [Algebra L K]
    [Fintype L] [Fintype K]
    (σ : K ≃ₐ[L] K),
    Nat.Prime p →
    Odd p →
    0 < m →
    n = 2 * m →
    q = p ^ m →
    Fintype.card L = q →
    Fintype.card K = q ^ 2 →
    ∀ b : K, b ≠ 0 →
      (((∃ x ∈ paperCircle q, ∃ y ∈ paperCircle q,
          x ≠ y ∧ paperQuadraticValue q b x = 0 ∧
            paperQuadraticValue q b y = 0) ↔
        ∃ θ : L, θ ≠ 0 ∧
          algebraMap L K θ = paperThetaValue q b ∧
          θ ^ ((q - 1) / 2) = -1))

end Audit.A3394s3
