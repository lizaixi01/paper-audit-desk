import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10903s48

def columnDegree {m n : ℕ} (E : Finset (Fin m × Fin n)) (j : Fin n) : ℕ :=
  (Finset.univ.filter (fun i : Fin m => (i, j) ∈ E)).card

def maxColumnDegree {m n : ℕ} (E : Finset (Fin m × Fin n)) : ℕ :=
  Finset.univ.sup (fun j : Fin n => columnDegree E j)

def l1Norm {k : ℕ} (v : Fin k → ℝ) : ℝ :=
  ∑ i : Fin k, |v i|

def claim_1 : Prop :=
  ∀ (m n : ℕ), 0 < n → n ≤ m →
  ∀ (E : Finset (Fin m × Fin n)) (x : Fin m → ℝ) (y : Fin n → ℝ),
    let x0 : ℝ := (∑ i : Fin m, x i) / (m : ℝ)
    x0 * (maxColumnDegree E : ℝ) * l1Norm y ≤
      (maxColumnDegree E : ℝ) * l1Norm x * l1Norm y / (m : ℝ)

end Audit.A10903s48
