import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3636s5

def nextIndex (n : ℕ) (i : Fin n) : Fin n :=
  ⟨(i.val + 1) % n, Nat.mod_lt _ (lt_of_le_of_lt (Nat.zero_le i.val) i.isLt)⟩

def IsSigning {V : Type} (G : SimpleGraph V) (s : V → V → ℤ) : Prop :=
  ∀ (u v : V), G.Adj u v → s u v = s v u ∧ (s u v = 1 ∨ s u v = -1)

def IsCycle {V : Type} (G : SimpleGraph V) {n : ℕ} (c : Fin n → V) : Prop :=
  3 ≤ n ∧ Function.Injective c ∧
    ∀ i : Fin n, G.Adj (c i) (c (nextIndex n i))

def cycleSign {V : Type} (s : V → V → ℤ) {n : ℕ} (c : Fin n → V) : ℤ :=
  Finset.prod (Finset.univ : Finset (Fin n))
    (fun i : Fin n => s (c i) (c (nextIndex n i)))

def IsBalanced {V : Type} (G : SimpleGraph V) (s : V → V → ℤ) : Prop :=
  ∀ (n : ℕ) (c : Fin n → V), IsCycle G c → cycleSign s c = 1

def negSign {V : Type} (s : V → V → ℤ) : V → V → ℤ :=
  fun u v => -s u v

def IsBipartite {V : Type} (G : SimpleGraph V) : Prop :=
  ∃ color : V → Bool, ∀ (u v : V), G.Adj u v → color u ≠ color v

def claim_1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (s : V → V → ℤ),
    IsSigning G s →
      ((IsBalanced G s ∧ IsBalanced G (negSign s)) ↔
        (IsBipartite G ∧ (IsBalanced G s ∨ IsBalanced G (negSign s))))

end Audit.A3636s5
