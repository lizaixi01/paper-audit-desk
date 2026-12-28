import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3006s17

noncomputable def edgeCount {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ :=
  Nat.card {p : Fin n × Fin n // G.Adj p.1 p.2} / 2

def HasCycleOfLength {n : ℕ} (G : SimpleGraph (Fin n)) (m : ℕ) : Prop :=
  ∃ f : Fin (m + 1) → Fin n,
    f ⟨0, Nat.succ_pos m⟩ = f ⟨m, Nat.lt_succ_self m⟩ ∧
    Function.Injective
      (fun i : Fin m =>
        f ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self m)⟩) ∧
    (∀ i : Fin m,
      G.Adj
        (f ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self m)⟩)
        (f ⟨Nat.succ i.val, Nat.succ_lt_succ i.isLt⟩))

def OddCycleFree {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) : Prop :=
  ¬ HasCycleOfLength G (2 * k + 1)

def IsTwoBlockCactus {n : ℕ} (G : SimpleGraph (Fin n)) (a b : ℕ) : Prop :=
  ∃ A B : Finset (Fin n),
    A.card = a ∧
    B.card = b ∧
    (A ∩ B).card = 1 ∧
    A ∪ B = Finset.univ ∧
    a + b = n + 1 ∧
    2 ≤ a ∧
    2 ≤ b ∧
    ∀ u v : Fin n,
      G.Adj u v ↔ u ≠ v ∧ ((u ∈ A ∧ v ∈ A) ∨ (u ∈ B ∧ v ∈ B))

def IsExtremalOddCycleFree {n : ℕ} (k : ℕ) (G : SimpleGraph (Fin n)) : Prop :=
  OddCycleFree G k ∧
  ∀ H : SimpleGraph (Fin n), OddCycleFree H k → edgeCount H ≤ edgeCount G

def claim_1 : Prop :=
  ∀ (k n s r : ℕ),
    5 ≤ 2 * k + 1 →
    2 * k + 1 ≤ n →
    n ≤ 4 * k - 1 →
    1 ≤ s →
    2 ≤ r →
    r ≤ 2 * k →
    n = (s - 1) * (2 * k - 1) + r →
    ∃ G : SimpleGraph (Fin n),
      IsTwoBlockCactus G (2 * k) (n - 2 * k + 1) ∧
      IsExtremalOddCycleFree k G ∧
      edgeCount G =
        (s - 1) * Nat.choose (2 * k) 2 + Nat.choose r 2

end Audit.A3006s17
