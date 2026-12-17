import Mathlib
import Audit.A4907
import Audit.A4907s3

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S4907s3

private theorem sortedBrackets {X : Type} {n : ℕ} (A : Fin n → Set X) (P : X → X → X)
    (hc : ∀ x y, P x y = P y x) :
    (∀ i j k, i < j → j < k → Audit.A4907.alt P (A i) (A j) (A k)) ↔
    (∀ i j k : Fin n, i < j → j < k → ∀ x ∈ A i, ∀ y ∈ A j, ∀ z ∈ A k,
      P x (P y z) = P (P x y) z ∧ P (P x y) z = P y (P x z)) := by
  unfold Audit.A4907.alt Audit.A4907.bracket
  constructor <;> intro h i j k hij hjk x hx y hy z hz
  · obtain ⟨h1,h2⟩ := h i j k hij hjk x hx y hy z hz
    rw [hc z x, hc (P x z) y] at h2
    exact ⟨(hc x (P y z)).trans h1.symm,h2⟩
  · obtain ⟨h1,h2⟩ := h i j k hij hjk x hx y hy z hz
    rw [hc y (P x z), hc x z] at h2
    exact ⟨h1.symm.trans (hc x (P y z)),h2⟩

theorem solution : Audit.A4907.claim_3 ↔ Audit.A4907s3.claim_1 := by
  constructor
  · intro h X P n A hc
    exact (h X n A P hc).trans (and_congr (sortedBrackets A P hc) Iff.rfl)
  · intro h X n A P hc
    exact (h X P n A hc).trans (and_congr (sortedBrackets A P hc).symm Iff.rfl)

end Sub.S4907s3
