import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3458s1

structure FusionData (ι : Type) [Fintype ι] [DecidableEq ι] where
  zero : ι
  star : ι → ι
  N : ι → ι → ι → ℕ
  star_zero : star zero = zero
  star_star : ∀ i, star (star i) = i
  unit_left : ∀ j k, N zero j k = if j = k then 1 else 0
  unit_right : ∀ i k, N i zero k = if i = k then 1 else 0
  assoc : ∀ i j k l, (∑ m, N i j m * N m k l) = (∑ m, N j k m * N i m l)

noncomputable def FPdim {ι : Type} [Fintype ι] [DecidableEq ι] (F : FusionData ι) (i : ι) : ℝ :=
  sSup {x : ℝ | ∃ v : ι → ℝ, (∃ a, v a ≠ 0) ∧ ∀ k, (∑ j, (F.N i j k : ℝ) * v j) = x * v k}

def claim_1 : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (F : FusionData ι) (i : ι),
    FPdim F i = 1 ↔ ∀ k, F.N i (F.star i) k = (if k = F.zero then 1 else 0)

end Audit.A3458s1
