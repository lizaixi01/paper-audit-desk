import Mathlib.Analysis.Complex.Norm
import Mathlib.Data.ZMod.Basic

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A6050s10

open scoped BigOperators Classical

/-- Characteristic (indicator) function of a finite subset A ⊆ ZMod p. -/
noncomputable def indFun {p : ℕ} (A : Finset (ZMod p)) (x : ZMod p) : ℂ :=
  if x ∈ A then 1 else 0

/-- Additive convolution (f * g)(x) = ∑_{y ∈ ZMod p} f(y) g(x - y) on ZMod p. -/
noncomputable def addConv {p : ℕ} [NeZero p] (f g : ZMod p → ℂ) (x : ZMod p) : ℂ :=
  ∑ y : ZMod p, f y * g (x - y)

/-- L^1 norm |f|_1 = ∑_{x ∈ ZMod p} ‖f(x)‖ on ZMod p. -/
noncomputable def l1Norm {p : ℕ} [NeZero p] (f : ZMod p → ℂ) : ℝ :=
  ∑ x : ZMod p, ‖f x‖

/-- Section 2.2 of arXiv:math/0509024v4:
If p is prime and A, B ⊆ Z/pZ, then |A * B|_1 = |A| |B|. -/
def claim_1 : Prop :=
  ∀ (p : ℕ) (hp : Nat.Prime p),
    haveI : NeZero p := ⟨hp.ne_zero⟩
    ∀ (A B : Finset (ZMod p)),
      l1Norm (addConv (indFun A) (indFun B)) = (A.card : ℝ) * (B.card : ℝ)

end Audit.A6050s10
