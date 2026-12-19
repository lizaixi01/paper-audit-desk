import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A7465

open scoped BigOperators

noncomputable def emul {K : Type} [Field K] {n : ℕ} (A : Fin n → Fin n → K)
    (x y : Fin n → K) : Fin n → K :=
  fun k => ∑ i : Fin n, x i * y i * A i k

noncomputable def rightProd {K : Type} [Field K] {n : ℕ} (A : Fin n → Fin n → K) :
    List (Fin n → K) → (Fin n → K)
  | [] => 0
  | x :: xs => xs.foldl (fun a b => emul A a b) x

def IsNil {K : Type} [Field K] {n : ℕ} (A : Fin n → Fin n → K) : Prop :=
  ∀ x : Fin n → K, ∃ m : ℕ, 0 < m ∧ rightProd A (List.replicate m x) = 0

def RightNilpotent {K : Type} [Field K] {n : ℕ} (A : Fin n → Fin n → K) : Prop :=
  ∃ s : ℕ, 0 < s ∧ ∀ l : List (Fin n → K), l.length = s → rightProd A l = 0

def IsUpperTri {K : Type} [Field K] {n : ℕ} (A : Fin n → Fin n → K) : Prop :=
  ∃ σ : Equiv.Perm (Fin n), ∀ i j : Fin n, j.val ≤ i.val → A (σ i) (σ j) = 0

def cycNext {k : ℕ} (j : Fin k) : Fin k :=
  if h : j.val + 1 < k then ⟨j.val + 1, h⟩ else ⟨0, by have := j.isLt; omega⟩

def claim_1 : Prop :=
  ∀ (n : ℕ) (K : Type) [Field K] (A : Fin n → Fin n → K), 1 ≤ n → IsNil A →
    ∀ (k : ℕ), 1 ≤ k → k ≤ n → ∀ i : Fin k → Fin n, Function.Injective i →
      ∏ j : Fin k, A (i j) (i (cycNext j)) = 0

def claim_2 : Prop :=
  ∀ (n : ℕ) (K : Type) [Field K] (A : Fin n → Fin n → K), 1 ≤ n →
    (IsUpperTri A ↔ RightNilpotent A) ∧ (RightNilpotent A ↔ IsNil A)

end Audit.A7465
