import Mathlib.Data.Finset.Card
import Mathlib.Data.Real.Basic

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4346s21

open scoped Classical

/-- A family F ⊆ 2^{[n]} is simply-rooted if for every A ∈ F there exists i ∈ A
such that the interval [i, A] = {B | i ∈ B ∧ B ⊆ A} is contained in F. -/
def IsSimplyRooted {n : ℕ} (F : Finset (Finset (Fin n))) : Prop :=
  ∀ A ∈ F, ∃ i ∈ A, ∀ B : Finset (Fin n), i ∈ B → B ⊆ A → B ∈ F

/-- An element i ∈ [n] is rare in F if |F_i| ≤ (1/2) |F|, where F_i = {A ∈ F | i ∈ A}. -/
def IsRare {n : ℕ} (F : Finset (Finset (Fin n))) (i : Fin n) : Prop :=
  ((F.filter (fun A => i ∈ A)).card : ℝ) ≤ (1 / 2 : ℝ) * (F.card : ℝ)

/-- Theorem 1.4* of arXiv:1708.01434v1:
There is an absolute constant c > 0 such that if F ⊆ 2^{[n]} is simply-rooted
and |F| ≤ (1/2 + c) 2^n, then there is some element i ∈ [n] that is rare in F. -/
def claim_1 : Prop :=
  ∃ c : ℝ, 0 < c ∧
    ∀ (n : ℕ) (F : Finset (Finset (Fin n))),
      IsSimplyRooted F →
      (F.card : ℝ) ≤ ((1 / 2 : ℝ) + c) * (2 : ℝ) ^ n →
      ∃ i : Fin n, IsRare F i

end Audit.A4346s21
