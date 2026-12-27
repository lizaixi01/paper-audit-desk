import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A9478s2

def IsNonincreasing {n : ℕ} (v : Fin n → ℝ) : Prop :=
  ∀ i j : Fin n, i ≤ j → v j ≤ v i

def Nonnegative {n : ℕ} (v : Fin n → ℝ) : Prop :=
  ∀ i : Fin n, 0 ≤ v i

def WeaklyMajorizedBy {n : ℕ} (u v : Fin n → ℝ) : Prop :=
  ∀ k : ℕ, 1 ≤ k → k ≤ n →
    (∑ i : Fin n, if i.val < k then u i else 0) ≤
    (∑ i : Fin n, if i.val < k then v i else 0)

noncomputable def pNorm {n : ℕ} (v : Fin n → ℝ) (p : ℝ) : ℝ :=
  Real.rpow (∑ i : Fin n, Real.rpow |v i| p) (1 / p)

def claim_1 : Prop :=
  ∀ (n : ℕ), 1 ≤ n → ∀ (x y : Fin n → ℝ),
    Nonnegative x → Nonnegative y →
    IsNonincreasing x → IsNonincreasing y →
    WeaklyMajorizedBy y x →
    ∀ p : ℝ, 1 < p →
      pNorm y p ≤ pNorm x p ∧
        (pNorm y p = pNorm x p ↔ x = y)

end Audit.A9478s2
