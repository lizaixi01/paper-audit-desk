import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A5117s11

open scoped BigOperators

def claim_1 : Prop :=
  ∀ (m n q : ℕ), 2 ≤ m → 1 ≤ q → q ≤ m →
    ∀ (r : Fin m) (J : ℕ → Finset (Fin m))
      (v ρ : Fin m → ℝ) (a lam : ℝ)
      (Qtilde : (ℕ → ℝ) → ℝ),
      (∀ k < q, (J k).Nonempty) →
      (∀ k < q, ∀ l < q, k ≠ l → Disjoint (J k) (J l)) →
      (∀ i : Fin m, ∃ k < q, i ∈ J k) →
      r ∈ J 0 →
      (v r *
          (∏ j ∈ (J 0).filter (fun j => j ≠ r), ρ j) *
          (∑ i ∈ J 0, v i) ^ ((J 0).card - 2) *
          Qtilde (fun k => ∑ i ∈ J k, v i) *
          (∑ s ∈ (Finset.univ : Finset (Fin (q - 1) → Fin m)).filter
              (fun s => ∀ k, s k ∈ J (k.val + 1)),
            ∏ k : Fin (q - 1),
              (v (s k) *
                (∏ j ∈ (J (k.val + 1)).filter (fun j => j ≠ s k), ρ j) *
                (∑ i ∈ J (k.val + 1), v i) ^ ((J (k.val + 1)).card - 2)))) =
        lam * v r *
          (∏ i ∈ Finset.univ.filter (fun i : Fin m => i ≠ r), ρ i) *
          (∏ k ∈ Finset.range q,
            (∑ i ∈ J k, v i) ^ ((J k).card - 1)) *
          (n : ℝ) ^ (q - 1) *
          ((lam * (∑ i : Fin m, v i) + (n : ℝ) * a) ^ (n - 1))

end Audit.A5117s11
