import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2861s5

def leftShift (A : Set ℕ) (n : ℕ) : Set ℕ :=
  {m | m + n ∈ A}

def tensorMem : (k : ℕ) → (Fin k → Ultrafilter ℕ) → Set (Fin k → ℕ) → Prop
  | 0, _, X => (fun i => 0) ∈ X
  | k + 1, U, X =>
      {n |
        tensorMem k (fun i => U i.succ)
          {t | Fin.cons n t ∈ X}}
        ∈ U ⟨0, Nat.zero_lt_succ k⟩

def pseudoMem : (k : ℕ) → (Fin k → Ultrafilter ℕ) → Set ℕ → Prop
  | 0, _, A => 0 ∈ A
  | k + 1, U, A =>
      {n |
        pseudoMem k (fun i => U i.succ) (leftShift A n)}
        ∈ U ⟨0, Nat.zero_lt_succ k⟩

def sumFun (k : ℕ) (x : Fin k → ℕ) : ℕ :=
  ∑ i, x i

def claim_1 : Prop :=
  ∀ (k : ℕ) (U : Fin k → Ultrafilter ℕ) (A : Set ℕ),
    pseudoMem k U A ↔ tensorMem k U (sumFun k ⁻¹' A)

end Audit.A2861s5
