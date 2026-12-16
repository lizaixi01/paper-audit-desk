import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3254s3

def claim_1 : Prop :=
  ∀ (c1 c2 : ℝ) (hc : c2 > c1 ∧ c1 > 0),
  ∀ (F : Type) [Field F] (P : Finset (F × F)) (L : Finset (Set (F × F)))
    (m n : ℕ) (hP : P.card = m) (hL : L.card = n)
    (hlines : ∀ ℓ ∈ L, ∃ a b c : F, (a ≠ 0 ∨ b ≠ 0) ∧ ℓ = {p : F × F | a * p.1 + b * p.2 = c})
    (K : ℝ)
    (hdeg : ∀ p ∈ P,
      c1 * K ≤ (Set.ncard {ℓ : Set (F × F) | ℓ ∈ L ∧ p ∈ ℓ} : ℝ) ∧
      (Set.ncard {ℓ : Set (F × F) | ℓ ∈ L ∧ p ∈ ℓ} : ℝ) ≤ c2 * K)
    (hK1 : K ≥ 4 * (n : ℝ) / (c1 * (m : ℝ)))
    (hK2 : K ≥ 8 / c1)
    (hK3 : K ^ 3 ≥ 2 ^ 6 * (n : ℝ) ^ 2 / (c1 ^ 3 * (m : ℝ))),
  ∃ p1 ∈ P, ∃ q1 ∈ P, p1 ≠ q1 ∧
  ∃ G : Finset (F × F),
    (G : Set (F × F)) ⊆ (P : Set (F × F)) \ {r : F × F | (q1.1 - p1.1) * (r.2 - p1.2) = (q1.2 - p1.2) * (r.1 - p1.1)} ∧
    (G.card : ℝ) ≥ c1 ^ 4 * K ^ 4 * (m : ℝ) / (2 ^ 9 * (n : ℝ) ^ 2) ∧
    ∃ L1 : Finset (Set (F × F)), (L1 : Set (Set (F × F))) ⊆ L ∧
      (∀ ℓ ∈ L1, p1 ∈ ℓ) ∧ (L1.card : ℝ) ≤ c2 * K ∧
      (G : Set (F × F)) ⊆ ⋃ ℓ ∈ (L1 : Set (Set (F × F))), ℓ ∧
    ∃ L2 : Finset (Set (F × F)), (L2 : Set (Set (F × F))) ⊆ L ∧
      (∀ ℓ ∈ L2, q1 ∈ ℓ) ∧ (L2.card : ℝ) ≤ c2 * K ∧
      (G : Set (F × F)) ⊆ ⋃ ℓ ∈ (L2 : Set (Set (F × F))), ℓ

end Audit.A3254s3
