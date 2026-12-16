import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4338

/-- Lemma 1: counting bound on the number of update times inside one update interval. -/
def claim_1 : Prop :=
  ∀ (n : ℕ) (taul tauu : ℝ) (t : Fin n → ℤ → ℝ),
    0 < taul →
    (∀ (i : Fin n) (k : ℤ), taul ≤ t i (k + 1) - t i k) →
    (∀ (i : Fin n) (k : ℤ), t i (k + 1) - t i k ≤ tauu) →
    ∀ (i : Fin n) (k : ℤ),
      {s : ℝ | ∃ (j : Fin n) (k' : ℤ), t j k' = s ∧ s ∈ Set.Ico (t i k) (t i (k + 1))}.ncard
        ≤ (Nat.floor (tauu / taul) + 1) * (n - 1) + 1

def Neighbor {V : Type} (E : V → V → Prop) (i : V) : Set V := {j | E j i}

/-- Proposition 1: the neighbors whose information agent i received at t_k^i are exactly the
neighbors with nonzero weight in A, and they are contained in the neighbors of G(A). -/
def claim_2 : Prop :=
  ∀ (V : Type) (E E0 : V → V → Prop) (a : V → V → ℝ),
    (∀ j i, E0 j i ↔ a i j ≠ 0) →
    (∀ j i, E0 j i → E j i) →
    ∀ i, Neighbor E0 i = {j | a i j ≠ 0} ∧ Neighbor E0 i ⊆ Neighbor E i

theorem prove_claim_2 : claim_2 := by
  intro V E E0 a h1 h2 i
  constructor
  · ext j
    exact h1 j i
  · intro j hj
    exact h2 j i hj

/-- Proposition 2: ignoring self-loops, the graph of the weight matrix A(t) has the same
neighbors as G^0(t). -/
def claim_3 : Prop :=
  ∀ (V : Type) (E0 : V → V → Prop) (a : V → V → ℝ),
    (∀ i, ¬ E0 i i) →
    (∀ j i, j ≠ i → (E0 j i ↔ a i j ≠ 0)) →
    (∀ j i, E0 j i → 0 < a i j) →
    ∀ i, Neighbor E0 i = {j | j ≠ i ∧ 0 < a i j}

theorem prove_claim_3 : claim_3 := by
  intro V E0 a hloop h1 h2 i
  ext j
  constructor
  · intro hj
    have hji : j ≠ i := by
      intro h
      rw [h] at hj
      exact hloop i hj
    exact ⟨hji, h2 j i hj⟩
  · rintro ⟨hji, hjpos⟩
    exact (h1 j i hji).mpr (ne_of_gt hjpos)

end Audit.A4338
