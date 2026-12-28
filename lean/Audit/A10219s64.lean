import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10219s64

open scoped BigOperators

noncomputable def vecNorm {d : ℕ} (x : Fin d → ℝ) : ℝ :=
  Real.sqrt (∑ j : Fin d, (x j) ^ 2)

noncomputable def outerMatrix {d : ℕ} (y : Fin d → ℝ) : Fin d → Fin d → ℝ :=
  fun a b => y a * y b

noncomputable def matVec {d : ℕ} (A : Fin d → Fin d → ℝ) (x : Fin d → ℝ) : Fin d → ℝ :=
  fun a => ∑ b : Fin d, A a b * x b

noncomputable def specNorm {d : ℕ} (A : Fin d → Fin d → ℝ) : ℝ :=
  sSup { r : ℝ | ∃ x : Fin d → ℝ, vecNorm x ≤ 1 ∧ r = vecNorm (matVec A x) }

noncomputable def maxVecNorm {N d : ℕ} (y : Fin N → Fin d → ℝ) : ℝ :=
  sSup { r : ℝ | ∃ i : Fin N, r = vecNorm (y i) }

noncomputable def boolToReal (b : Bool) : ℝ :=
  if b then 1 else 0

noncomputable def centeredSum {N d : ℕ} (y : Fin N → Fin d → ℝ) (p : ℝ)
    (bits : Fin N → Bool) : Fin d → Fin d → ℝ :=
  fun a b => ∑ i : Fin N, (boolToReal (bits i) - p) * outerMatrix (y i) a b

def claim_1 : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (d N : ℕ), 0 < d → 0 < N →
      ∀ (p : ℝ), 0 < p → p ≤ 1 →
        ∀ (y : Fin N → Fin d → ℝ),
          C * Real.sqrt (Real.log (d : ℝ) / p) * maxVecNorm y < 1 →
            ∀ bits : Fin N → Bool,
              (p = 1 → ∀ i : Fin N, bits i = true) →
                (1 / p) * specNorm (centeredSum y p bits) ≤
                  C * Real.sqrt (Real.log (d : ℝ) / p) * maxVecNorm y

end Audit.A10219s64
