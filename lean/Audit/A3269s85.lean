import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3269s85

def rsCode {α : Type} [Field α] (D : Finset α) (k : Nat) : Set (α → α) :=
  {v | ∃ f : Polynomial α, (f = 0 ∨ f.natDegree < k) ∧ ∀ x ∈ D, v x = Polynomial.eval x f}

noncomputable def hammingDist {α : Type} [Field α] [Fintype α] (D : Finset α) (u v : α → α) : Nat :=
  Nat.card {x : α // x ∈ D ∧ u x ≠ v x}

def deepHole {α : Type} [Field α] [Fintype α] (D : Finset α) (n k : Nat) (u : α → α) : Prop :=
  ∃ v ∈ rsCode D k, hammingDist D u v = n - k ∧ ∀ w ∈ rsCode D k, n - k ≤ hammingDist D u w

def claim_1 : Prop :=
  ∀ (q n k : Nat) (α : Type) [Fintype α] [Field α],
    Fintype.card α = q →
    ∀ (D : Finset α) (u : Polynomial α),
      q ≥ n ∧ n ≥ q - 1 ∧ q > 5 ∧
      D.card = n ∧ 0 < n ∧ 1 ≤ k ∧ k ≤ n ∧ u.natDegree = k + 1 ∧ 2 < k ∧ k < q - 3 →
        ¬ deepHole D n k (fun x => Polynomial.eval x u)

end Audit.A3269s85
