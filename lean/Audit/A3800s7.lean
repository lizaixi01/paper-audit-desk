import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3800s7

open Classical in
def claim_1 : Prop :=
  ∀ (n d k : ℕ) (ε : ℝ) (v : Fin n → Fin d → ℝ),
    0 < ε →
    24 * Real.log (n : ℝ) / ε ^ 2 ≤ (k : ℝ) →
    (1 : ℝ) - 1 / (n : ℝ) ≤
      ((Finset.univ.filter (fun s : Fin k × Fin d → Bool =>
        ∀ i j : Fin n,
          (1 - ε) * (∑ l : Fin d, (v i l - v j l) ^ 2) ≤
            (∑ a : Fin k, (∑ l : Fin d,
              (if s (a, l) then 1 / Real.sqrt (k : ℝ)
               else -(1 / Real.sqrt (k : ℝ))) * (v i l - v j l)) ^ 2) ∧
          (∑ a : Fin k, (∑ l : Fin d,
              (if s (a, l) then 1 / Real.sqrt (k : ℝ)
               else -(1 / Real.sqrt (k : ℝ))) * (v i l - v j l)) ^ 2) ≤
            (1 + ε) * (∑ l : Fin d, (v i l - v j l) ^ 2))).card : ℝ)
        / (2 : ℝ) ^ (k * d)

end Audit.A3800s7
