import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

set_option autoImplicit false

namespace Audit.A2393

open Finset
open scoped BigOperators

def pathGradient {n : Nat} (x : Fin n → Fin 2) (i : Fin n) : Nat :=
  (if h : 0 < i.val then (x ⟨i.val-1, by omega⟩).val else 0) +
    (if h : i.val + 1 < n then (x ⟨i.val+1,h⟩).val else 0)

def claim_2 : Prop :=
  ∀ n : Nat, 2 ≤ n → ∀ z : Fin n → Fin 3, ∃ x : Fin n → Fin 2,
    n ≤ 3 * ((Finset.univ : Finset (Fin n)).filter
      (fun i => pathGradient x i = (z i).val)).card

def claim_3 : Prop :=
  ∀ (n : Nat) (x : Fin n → ℝ), 0 < n → (∀ i, 0 ≤ x i ∧ x i ≤ 1) →
    ∃ k : Nat, k < n ∧
      (∑ i : Fin n, ((∑ j : Fin n, x j) - x i - (k : ℝ))^2) ≤ 4*(n:ℝ)

end Audit.A2393
