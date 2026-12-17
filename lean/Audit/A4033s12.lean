import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.SDiff
import Mathlib.Order.Interval.Finset.Nat

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4033s12

-- Theorem 11, proof. Both branches give a shifted, intersecting non-star
-- family containing C. The codomain here is exactly the printed star at 1.
def claim_1 : Prop :=
  ∀ (n r : ℕ) (𝓕' : Finset (Finset ℕ)),
    2 ≤ r → 2 * r < n →
    (∀ F ∈ 𝓕', F ⊆ Finset.Icc 1 n ∧ F.card = r) →
    (∀ F ∈ 𝓕', ∀ G ∈ 𝓕', (F ∩ G).Nonempty) →
    (∀ x ∈ Finset.Icc 1 n, ∃ F ∈ 𝓕', x ∉ F) →
    (∀ F ∈ 𝓕', ∀ i j : ℕ, 1 ≤ j → j < i → i ≤ n →
      i ∈ F → j ∉ F → insert j (F.erase i) ∈ 𝓕') →
    let C := Finset.Icc 2 (r + 1)
    C ∈ 𝓕' →
    let κ := fun F : Finset ℕ =>
      ((Finset.Icc 0 r).filter fun k => (F ∩ Finset.Icc 1 (2 * k)).card = k).sup id
    let φ := fun F : Finset ℕ =>
      let I := Finset.Icc 1 (2 * κ F)
      if 1 ∈ F then F else (F \ I) ∪ (I \ F)
    let φ' := fun F : Finset ℕ => if F = C then C else φ F
    ∀ F ∈ 𝓕', φ' F ⊆ Finset.Icc 1 n ∧ (φ' F).card = r ∧ 1 ∈ φ' F

end Audit.A4033s12
