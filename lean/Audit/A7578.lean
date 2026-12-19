import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A7578

abbrev Region {n : ℕ} (l u : Fin n → ℝ) :=
  {x : Fin n → ℝ // ∀ i, l i ≤ x i ∧ x i ≤ u i}

def efficient {X : Type} {m : ℕ} (F : X → Fin m → ℝ) (x : X) : Prop :=
  ¬ ∃ y, (∀ i, F y i ≤ F x i) ∧ ∃ j, F y j < F x j

def weakEfficient {X : Type} {m : ℕ} (F : X → Fin m → ℝ) (x : X) : Prop :=
  ¬ ∃ y, ∀ i, F y i < F x i

def psMin {X : Type} {m : ℕ} (F : X → Fin m → ℝ) (a r : Fin m → ℝ)
    (x : X) (t : ℝ) : Prop :=
  (∀ i, F x i ≤ a i + t * r i) ∧
  ∀ (y : X) (s : ℝ), (∀ i, F y i ≤ a i + s * r i) → t ≤ s

def claim_1 : Prop :=
  ∀ n m : ℕ, 0 < n → 0 < m → ∀ (l u : Fin n → ℝ)
    (F : Region l u → Fin m → ℝ) (x : Region l u),
    (efficient F x → ∀ r : Fin m → ℝ, (∀ i, 0 ≤ r i) → r ≠ 0 →
      psMin F (F x) r x 0) ∧
    (∀ (a r : Fin m → ℝ) (t : ℝ), psMin F a r x t → weakEfficient F x)

def claim_2 : Prop :=
  ∀ n m : ℕ, 0 < n → 0 < m → ∀ (l u : Fin n → ℝ)
    (F : Region l u → Fin m → ℝ) (x : Region l u), efficient F x →
    ∀ (z : Fin m → ℝ) (k : ℝ), z ≠ 0 → ∀ r : Fin m → ℝ,
    (∀ i, 0 ≤ r i) → (∑ i, z i * r i) ≠ 0 →
    ∃ (a : Fin m → ℝ) (t : ℝ), (∑ i, z i * a i) = k ∧ psMin F a r x t

end Audit.A7578
