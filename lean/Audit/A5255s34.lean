import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A5255s34

def U (x : ℝ) := 0 ≤ x ∧ x ≤ 1
abbrev Op := ℝ → ℝ → ℝ
def basic (T : Op) : Prop :=
  (∀ x y, U x → U y → U (T x y) ∧ T x y=T y x) ∧
  (∀ x y z, U x → U y → U z → y ≤ z → T x y ≤ T x z) ∧
  ∀ x, U x → T x 1=x ∧ T 1 x=x
def assoc (T : Op) : Prop :=
  ∀ x y z, U x → U y → U z → T (T x y) z=T x (T y z)
def triangular (T : Op) := basic T ∧ assoc T

noncomputable def projectN (n : ℕ) (x : ℝ) := (⌊(n:ℝ)*x⌋ : ℝ)/n
noncomputable def discrete (n : ℕ) (T : Op) : Op :=
  fun x y => if x < 1 ∧ y < 1 then
    projectN n (T (projectN n x) (projectN n y)) else min x y

noncomputable def blocks : Op := fun x y =>
  if max x y ≤ 1/3 then max 0 (x+y-1/3)
  else if 1/3 ≤ min x y then max (1/3) (x+y-1) else min x y

def claim_1 : Prop := ∀ n : ℕ, 1 ≤ n → triangular (discrete n blocks)

end Audit.A5255s34
