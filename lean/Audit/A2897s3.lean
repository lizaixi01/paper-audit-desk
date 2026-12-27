import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2897s3

def cycleVertex {V : Type} {m : ℕ} (x : Fin (m + 1) → V) (i : Fin m) : V :=
  x ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩

def cycleNextVertex {V : Type} {m : ℕ} (x : Fin (m + 1) → V) (i : Fin m) : V :=
  x ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩

def IsSimpleCycleSeq {V : Type} (m : ℕ) (x : Fin (m + 1) → V) : Prop :=
  3 ≤ m ∧
  (∀ i j : Fin m, cycleVertex x i = cycleVertex x j → i = j) ∧
  x ⟨0, Nat.succ_pos m⟩ = x ⟨m, Nat.lt_succ_self m⟩

def HasCycleTransversalOfLength {n m : ℕ} {V : Type}
    (G : Fin n → SimpleGraph V) : Prop :=
  ∃ (x : Fin (m + 1) → V) (phi : Fin m → Fin n),
    IsSimpleCycleSeq m x ∧
    Function.Injective phi ∧
    ∀ i : Fin m, (G (phi i)).Adj (cycleVertex x i) (cycleNextVertex x i)

def HasHamiltonianTransversal {n : ℕ} {V : Type}
    (G : Fin n → SimpleGraph V) : Prop :=
  ∃ (x : Fin (n + 1) → V) (phi : Fin n → Fin n),
    IsSimpleCycleSeq n x ∧
    Function.Bijective phi ∧
    (∀ v : V, ∃ i : Fin n, cycleVertex x i = v) ∧
    ∀ i : Fin n, (G (phi i)).Adj (cycleVertex x i) (cycleNextVertex x i)

def claim_1 : Prop :=
  ∀ (n : ℕ) (V : Type) (G : Fin n → SimpleGraph V),
    5 ≤ n →
    Nat.card V = n →
    (∀ i : Fin n, ∀ v : V,
      n ≤ 2 * Nat.card {w : V // (G i).Adj v w}) →
    ¬ HasHamiltonianTransversal G →
    HasCycleTransversalOfLength (n := n) (m := n - 1) G

end Audit.A2897s3
