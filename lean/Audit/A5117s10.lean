import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A5117s10

open scoped BigOperators

private def partitionFamilies (m q : ℕ) : Finset (Finset (Finset (Fin m))) :=
  Finset.univ.filter fun P =>
    P.card = q ∧
      (∀ B ∈ P, B.Nonempty) ∧
      (∀ A ∈ P, ∀ B ∈ P, A ≠ B → Disjoint A B) ∧
      (∀ i : Fin m, ∃ B ∈ P, i ∈ B)

def claim_1 : Prop :=
  ∀ (m n q : ℕ), 2 ≤ m → 1 ≤ q → q ≤ m →
    ∀ (r : Fin m) (v ρ : Fin m → ℝ) (a lam : ℝ)
      (contribution : Finset (Finset (Fin m)) → ℝ),
      (∑ P ∈ partitionFamilies m q, contribution P) =
        lam * v r *
          (∏ i ∈ Finset.univ.filter (fun i : Fin m => i ≠ r), ρ i) *
          (∑ i : Fin m, v i) ^ (m - q) *
          (n : ℝ) ^ (q - 1) *
          ((lam * (∑ i : Fin m, v i) + (n : ℝ) * a) ^ (n - 1)) *
          (Nat.choose (m - 1) (q - 1) : ℝ)

end Audit.A5117s10
