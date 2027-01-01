import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10232s33

def l1Norm {m : ℕ} (v : Fin m → ℝ) : ℝ :=
  ∑ i : Fin m, |v i|

def claim_1 : Prop :=
  ∀ (n p : ℕ), 0 < n → 0 < p →
  ∀ (X : Matrix (Fin n) (Fin p) ℝ)
    (β : Fin p → ℝ) (z y : Fin n → ℝ) (lambda_p : ℝ),
    0 < lambda_p →
    (∀ j : Fin p, (∑ i : Fin n, (X i j) ^ 2) = 1) →
    y = Matrix.mulVec X β + z →
    (∀ j : Fin p,
      |(Matrix.mulVec (Matrix.transpose X) z) j| ≤ lambda_p) →
    ∀ beta_hat : Fin p → ℝ,
      (∀ j : Fin p,
        |(Matrix.mulVec (Matrix.transpose X)
          (y - Matrix.mulVec X beta_hat)) j| ≤ lambda_p) →
      (∀ beta_tilde : Fin p → ℝ,
        (∀ j : Fin p,
          |(Matrix.mulVec (Matrix.transpose X)
            (y - Matrix.mulVec X beta_tilde)) j| ≤ lambda_p) →
        l1Norm beta_hat ≤ l1Norm beta_tilde) →
      let h : Fin p → ℝ := fun i => beta_hat i - β i;
      (∑ i : Fin p, if β i = 0 then |h i| else 0) ≤
        (∑ i : Fin p, if β i = 0 then 0 else |h i|) ∧
      ∀ j : Fin p,
        |(Matrix.mulVec (Matrix.transpose X)
          (Matrix.mulVec X h)) j| ≤ 2 * lambda_p

end Audit.A10232s33
