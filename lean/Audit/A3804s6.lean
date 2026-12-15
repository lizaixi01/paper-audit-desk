import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3804s6

def claim_1 : Prop :=
  ∀ (q N ℓ t : ℕ) (C : Set (Set (Fin N → Fin q))) (V : Set (Fin N → Fin q)),
    2 ≤ q →
    ℓ ≤ N →
    C.Nonempty →
    (∀ c ∈ C, c.ncard = ℓ) →
    (∀ X ∈ C, ∀ Y ∈ C, X ≠ Y → 2 * t ≤ (X ∪ Y).ncard - (X ∩ Y).ncard) →
    let s := (t - 1) / 2
    let gcq : ℕ → ℕ → ℕ := fun n k => ∏ i ∈ Finset.range k, (q ^ (n - i) - 1) / (q ^ (k - i) - 1)
    let S := fun r : ℕ => {U : Set (Fin N → Fin q) | U.ncard = ℓ ∧ (U ∪ V).ncard - (U ∩ V).ncard ≤ 2 * r}
    ((C.ncard : ℚ) ≤ (Nat.card {U : Set (Fin N → Fin q) | U.ncard = ℓ} : ℚ) / (S s).ncard ∧
      (Nat.card {U : Set (Fin N → Fin q) | U.ncard = ℓ} : ℚ) / (S s).ncard = (gcq N ℓ : ℚ) / (S s).ncard ∧
      (gcq N ℓ : ℚ) / (S s).ncard < (gcq N ℓ : ℚ) / ((q ^ (s ^ 2) * gcq ℓ s * gcq (N - ℓ) s : ℕ) : ℚ) ∧
      (gcq N ℓ : ℚ) / ((q ^ (s ^ 2) * gcq ℓ s * gcq (N - ℓ) s : ℕ) : ℚ) < 4 * (q ^ ((ℓ - s) * (N - s - ℓ)) : ℚ)) ∧
    ∃ C' : Set (Set (Fin N → Fin q)),
      (∀ X ∈ C', ∀ Y ∈ C', X ≠ Y → 2 * t ≤ (X ∪ Y).ncard - (X ∩ Y).ncard) ∧
      ((C.ncard : ℚ) ≥ (Nat.card {U : Set (Fin N → Fin q) | U.ncard = ℓ} : ℚ) / (S (t - 1)).ncard ∧
        (Nat.card {U : Set (Fin N → Fin q) | U.ncard = ℓ} : ℚ) / (S (t - 1)).ncard = (gcq N ℓ : ℚ) / (S (t - 1)).ncard ∧
        (gcq N ℓ : ℚ) / (S (t - 1)).ncard > (gcq N ℓ : ℚ) / (((t - 1) * q ^ ((t - 1) ^ 2) * gcq ℓ t * gcq (N - ℓ) (t - 1) : ℕ) : ℚ) ∧
        (gcq N ℓ : ℚ) / (((t - 1) * q ^ ((t - 1) ^ 2) * gcq ℓ t * gcq (N - ℓ) (t - 1) : ℕ) : ℚ) > (1 / (16 * t) : ℚ) * (q ^ ((ℓ - t + 1) * (N - t - ℓ + 1)) : ℚ))

end Audit.A3804s6
