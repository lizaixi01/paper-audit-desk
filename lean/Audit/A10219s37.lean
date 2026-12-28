import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10219s37

def e1 (n : ℕ) : Fin n → ℝ :=
  fun i => if i.val = 0 then (1 : ℝ) else 0

def e2 (n : ℕ) : Fin n → ℝ :=
  fun i => if i.val = 1 then (1 : ℝ) else 0

noncomputable def u1 (n : ℕ) : Fin n → ℝ :=
  fun i => (e1 n i + e2 n i) / Real.sqrt (2 : ℝ)

noncomputable def u2 (n : ℕ) : Fin n → ℝ :=
  fun i => (e1 n i - e2 n i) / Real.sqrt (2 : ℝ)

noncomputable def exampleMatrix (n : ℕ) (sigma1 sigma2 : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => sigma1 * (u1 n i * u1 n j) + sigma2 * (u2 n i * u2 n j)

def claim_1 : Prop :=
  ∀ (n : ℕ), 2 ≤ n →
    ∀ (sigma1 sigma2 : ℝ), 0 < sigma1 → 0 < sigma2 →
      ∀ (i j : Fin n), (2 ≤ i.val ∨ 2 ≤ j.val) →
        exampleMatrix n sigma1 sigma2 i j = 0

end Audit.A10219s37
