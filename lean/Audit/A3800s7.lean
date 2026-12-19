import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3800s7

noncomputable def sqnorm (d : ℕ) (w : Fin d → ℝ) : ℝ := ∑ i, (w i) ^ 2

noncomputable def constructQ (k d : ℕ) (ω : Fin k → Fin d → Bool) : Matrix (Fin k) (Fin d) ℝ :=
  fun i j => if ω i j then 1 / Real.sqrt (k : ℝ) else -1 / Real.sqrt (k : ℝ)

noncomputable def uniformProb (k d : ℕ) (S : Set (Fin k → Fin d → Bool)) : ℝ :=
  (S.ncard : ℝ) / (2 ^ (k * d) : ℝ)

set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  ∀ (n d : ℕ) (hn : 1 ≤ n) (ε : ℝ) (hε : 0 < ε)
    (v : Fin n → (Fin d → ℝ)) (k : ℕ) (hk : 0 < k)
    (hk2 : (k : ℝ) ≥ 24 * Real.log (n : ℝ) / ε ^ 2),
    uniformProb k d {ω : Fin k → Fin d → Bool |
      ∀ i j : Fin n,
        (1 - ε) * sqnorm d (v i - v j) ≤
          sqnorm k (Matrix.mulVec (constructQ k d ω) (v i) - Matrix.mulVec (constructQ k d ω) (v j)) ∧
          sqnorm k (Matrix.mulVec (constructQ k d ω) (v i) - Matrix.mulVec (constructQ k d ω) (v j)) ≤
          (1 + ε) * sqnorm d (v i - v j)
    } ≥ 1 - 1 / (n : ℝ)

end Audit.A3800s7
