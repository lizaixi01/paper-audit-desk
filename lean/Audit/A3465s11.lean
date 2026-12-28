import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3465s11

def HasCycleOfLength (V : Type) (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ hk : 3 ≤ k, ∃ f : Fin k → V, Function.Injective f ∧
    ∀ i : Fin k,
      G.Adj (f i)
        (f ⟨(i.val + 1) % k, Nat.mod_lt (i.val + 1) (Nat.lt_of_lt_of_le (Nat.succ_pos 2) hk)⟩)

def IsGirth (V : Type) (G : SimpleGraph V) (g : ℕ) : Prop :=
  HasCycleOfLength V G g ∧
    ∀ k : ℕ, k < g → ¬ HasCycleOfLength V G k

def IsCircumference (V : Type) (G : SimpleGraph V) (c : ℕ) : Prop :=
  HasCycleOfLength V G c ∧
    ∀ k : ℕ, c < k → ¬ HasCycleOfLength V G k

def WeaklyPancyclic (V : Type) (G : SimpleGraph V) : Prop :=
  ∃ g c : ℕ,
    IsGirth V G g ∧ IsCircumference V G c ∧
      ∀ k : ℕ, g ≤ k → k ≤ c → HasCycleOfLength V G k

def Pancyclic (V : Type) [Fintype V] (G : SimpleGraph V) : Prop :=
  WeaklyPancyclic V G ∧
    IsGirth V G 3 ∧
    IsCircumference V G (Fintype.card V)

def IsKRR (V : Type) (G : SimpleGraph V) (r : ℕ) : Prop :=
  ∃ A B : Set V,
    (∀ x : V, x ∈ A ∨ x ∈ B) ∧
    (∀ x : V, ¬ (x ∈ A ∧ x ∈ B)) ∧
    Nat.card {x : V // x ∈ A} = r ∧
    Nat.card {x : V // x ∈ B} = r ∧
    (∀ x y : V,
      G.Adj x y ↔ (x ∈ A ∧ y ∈ B) ∨ (x ∈ B ∧ y ∈ A))

def claim_1 : Prop :=
  ∀ (n : ℕ) (V : Type) [Fintype V] (G : SimpleGraph V),
    Fintype.card V = n →
    (∀ v : V, n ≤ 2 * Nat.card {w : V // G.Adj v w}) →
      Pancyclic V G ∨
        ∃ r : ℕ, n = 2 * r ∧ IsKRR V G r

end Audit.A3465s11
