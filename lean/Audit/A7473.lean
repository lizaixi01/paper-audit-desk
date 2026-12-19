import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A7473

def restrictParts {s p : ℕ} (h : s ≤ p) (a : Fin p → ℕ) : Fin s → ℕ :=
  fun i => a (Fin.castLE h i)

def crossEdges {m : ℕ} (a : Fin m → ℕ) : ℕ :=
  ∑ i : Fin m, ∑ j : Fin m, if i < j then a i * a j else 0

noncomputable def turanEdgesNat (n p : ℕ) : ℕ :=
  sSup {e | ∃ a : Fin p → ℕ, (∑ i, a i) = n ∧ e = crossEdges a}

def claim_11 : Prop :=
  ∀ (n p s : ℕ) (hsp : s ≤ p), 1 ≤ n → 1 ≤ p →
    ∀ a : Fin p → ℕ, (∑ i, a i) = n → (∀ i : Fin s, 1 ≤ restrictParts hsp a i) →
    (∑ i : Fin s, restrictParts hsp a i *
        (∑ j : Fin s, if i < j then restrictParts hsp a j else 0))
      = crossEdges (restrictParts hsp a) ∧
    crossEdges a ≤ turanEdgesNat n p

theorem crossEdges_eq_sum_mul (m : ℕ) (a : Fin m → ℕ) :
    crossEdges a = ∑ i : Fin m, a i * (∑ j : Fin m, if i < j then a j else 0) := by
  simp only [crossEdges, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : i < j <;> simp [h]

theorem crossEdges_le_sq (p n : ℕ) (b : Fin p → ℕ) (hb : (∑ i, b i) = n) :
    crossEdges b ≤ n * n := by
  have h1 : crossEdges b ≤ (∑ i : Fin p, b i) * (∑ j : Fin p, b j) := by
    rw [crossEdges_eq_sum_mul]
    calc ∑ i : Fin p, b i * (∑ j : Fin p, if i < j then b j else 0)
        ≤ ∑ i : Fin p, b i * (∑ j : Fin p, b j) := by
          apply Finset.sum_le_sum
          intro i _
          apply Nat.mul_le_mul_left
          apply Finset.sum_le_sum
          intro j _
          by_cases h : i < j <;> simp [h]
      _ = (∑ i : Fin p, b i) * (∑ j : Fin p, b j) := (Finset.sum_mul ..).symm
  rwa [hb] at h1

theorem prove_claim_11 : claim_11 := by
  intro n p s hsp hn hp a ha hpos
  constructor
  · exact (crossEdges_eq_sum_mul s (restrictParts hsp a)).symm
  · apply le_csSup
    · exact ⟨n * n, by rintro x ⟨b, hb, rfl⟩; exact crossEdges_le_sq p n b hb⟩
    · exact ⟨a, ha, rfl⟩

end Audit.A7473
