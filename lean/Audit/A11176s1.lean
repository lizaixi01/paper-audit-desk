import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A11176s1

open Finset

noncomputable def width2 (k : ℕ) (s : ℝ) := s / ((k:ℝ)-1)

noncomputable def left2 (k : ℕ) (m s x : ℝ) :=
  if x = m+s ∨ s = 0 then x
  else m + (⌊(x-m)/width2 k s⌋₊ : ℝ) * width2 k s

noncomputable def up2 (k : ℕ) (m s x : ℝ) :=
  if x = m+s ∨ s = 0 then 0
  else (x - left2 k m s x) / width2 k s

noncomputable def coin2 (p : ℝ) (b : Bool) := if b then p else 1-p

noncomputable def out2 (k : ℕ) (m s x : ℝ) (b : Bool) :=
  if x = m+s ∨ s = 0 then x
  else if b then left2 k m s x + width2 k s else left2 k m s x

variable {n d : ℕ}

noncomputable def mse2 (k : ℕ) (X : Fin n → Fin d → ℝ) (m s : Fin n → ℝ) : ℝ :=
  ∑ j : Fin d, ∑ b : Fin n → Bool,
    (∏ i, coin2 (up2 k (m i) (s i) (X i j)) (b i)) *
    ((∑ i, (out2 k (m i) (s i) (X i j) (b i) - X i j)) / (n:ℝ)) ^ 2

def claim_1 : Prop :=
  ∀ n d k : ℕ, 0 < n → 0 < d → 2 < k →
    ∀ (X : Fin n → Fin d → ℝ) (m M s : Fin n → ℝ),
    (∀ i, IsLeast (Set.range (X i)) (m i) ∧ IsGreatest (Set.range (X i)) (M i) ∧
      M i - m i ≤ s i ∧ s i ≤ Real.sqrt 2 * Real.sqrt (∑ j, X i j ^ 2)) →
    mse2 k X m s ≤ (d:ℝ) / (2 * n * ((k:ℝ)-1)^2) *
      (1/(n:ℝ) * ∑ i, ∑ j, X i j ^ 2)

end Audit.A11176s1
