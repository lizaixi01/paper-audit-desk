import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3506s5

def hasVertexDisjointStars
    {k : ℕ} (d : Fin k → ℕ) (B : Finset ℕ) (a : Fin k → ℕ)
    (E : Finset (ℕ × ℕ)) : Prop :=
  ∃ S : Fin k → Finset ℕ,
    (∀ i, S i ⊆ B) ∧
    (∀ i, (S i).card = d i) ∧
    (∀ i j, i ≠ j → Disjoint (S i) (S j)) ∧
    (∀ i, ∀ b, b ∈ S i → (a i, b) ∈ E)

noncomputable def starEventProbability
    (k : ℕ) (d : Fin k → ℕ) (A B : Finset ℕ) (a : Fin k → ℕ)
    (p : ℝ) : ℝ :=
  letI := Classical.propDecidable
  let edgeUniverse : Finset (ℕ × ℕ) := A.product B
  edgeUniverse.powerset.sum (fun E : Finset (ℕ × ℕ) =>
    if hasVertexDisjointStars d B a E then
      p ^ E.card * (1 - p) ^ (edgeUniverse.card - E.card)
    else 0)

def claim_1 : Prop :=
  ∀ (Δ : ℕ → ℕ) (k : ℕ → ℕ) (p : ℕ → ℝ)
    (d : (l : ℕ) → Fin (k l) → ℕ)
    (A B : ℕ → Finset ℕ)
    (a : (l : ℕ) → Fin (k l) → ℕ),
    (∀ᶠ l in Filter.atTop,
      0 < l ∧
      0 < k l ∧
      (∀ i : Fin (k l), 0 < d l i) ∧
      (∀ i : Fin (k l), d l i ≤ Δ l) ∧
      (Finset.univ : Finset (Fin (k l))).sum (fun i => d l i) = l ∧
      A l = (Finset.univ : Finset (Fin (k l))).image (a l) ∧
      (A l).card = k l ∧
      Disjoint (A l) (B l) ∧
      (B l).card = l ∧
      0 ≤ p l ∧ p l ≤ 1 ∧
      2 * (Δ l : ℝ) * Real.log (l : ℝ) / (l : ℝ) ≤ p l) →
    Filter.Tendsto
      (fun l : ℕ => starEventProbability (k l) (d l) (A l) (B l) (a l) (p l))
      Filter.atTop (nhds (1 : ℝ))

end Audit.A3506s5
