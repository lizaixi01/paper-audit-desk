import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3816s89

open scoped BigOperators

abbrev Tensor (l m n : ℕ) := Fin l → Fin m → Fin n → ℝ
def inner {l m n : ℕ} (A B : Tensor l m n) : ℝ := ∑ i, ∑ j, ∑ k, A i j k*B i j k
def normSquare {l m n : ℕ} (A : Tensor l m n) : ℝ := ∑ i, ∑ j, ∑ k, |A i j k|^2
def claim_1 : Prop :=
  ∀ (l m n : ℕ) (A : Tensor l m n),
    normSquare A = inner A A ∧
    ∀ (x : Fin l → ℝ) (y : Fin m → ℝ) (z : Fin n → ℝ),
      inner A (fun i j k => x i*y j*z k) = ∑ i, ∑ j, ∑ k, A i j k*(x i*y j*z k)

end Audit.A3816s89
