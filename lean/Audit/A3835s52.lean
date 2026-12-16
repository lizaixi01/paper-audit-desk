import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3835s52

noncomputable def commonNeighbors {V : Type*} [Fintype V]
    (G : SimpleGraph V) (u v : V) : ℕ := by
  classical
  exact (Finset.univ.filter (fun w => G.Adj u w ∧ G.Adj w v)).card

noncomputable def maxDegree {V : Type*} [Fintype V]
    (G : SimpleGraph V) : ℕ := by
  classical
  exact Finset.sup Finset.univ (fun v => G.degree v)

def StronglyRegular {V : Type*} [Fintype V] (G : SimpleGraph V) : Prop :=
  ∃ k l : ℕ, k ≤ l ∧
    ∀ u v : V, u ≠ v →
      (G.Adj u v → commonNeighbors G u v = k) ∧
      (¬G.Adj u v → commonNeighbors G u v = l)

def claim_1 : Prop :=
  ∀ {V : Type*} [Fintype V] (G : SimpleGraph V),
    G.Connected → StronglyRegular G →
    ∃ k l : ℕ, 0 ≤ k ∧ k ≤ l ∧
      (maxDegree G : ℤ) ^ 2 -
        (maxDegree G : ℤ) * ((k : ℤ) - (l : ℤ) + 1) >
          (l : ℤ) * ((Fintype.card V : ℤ) - 1) ∧
      ∀ u v : V, u ≠ v →
        (G.Adj u v → commonNeighbors G u v = k) ∧
        (¬G.Adj u v → commonNeighbors G u v = l)

end Audit.A3835s52
