import Mathlib
import Audit.A3500
import Audit.A3500s19

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3500s19

open scoped BigOperators

theorem solution : Audit.A3500.claim_19 ↔ Audit.A3500s19.claim_1 := by
  unfold Audit.A3500.claim_19 Audit.A3500s19.claim_1
  have readVariation (n : ℕ) (U : Finset (Fin n → Bool)) :
      (Audit.A3500.coordDiff U : Set (Fin n)) =
        Audit.A3500s19.coordinateVariation (U : Set (Fin n → Bool)) := by
    ext i
    simp only [Audit.A3500.coordDiff, Audit.A3500s19.coordinateVariation,
      Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq]
  have readDiff (n : ℕ) (u v : Fin n → Bool) :
      (Audit.A3500.diffSet u v : Set (Fin n)) = {i | u i ≠ v i} := by
    ext i
    simp only [Audit.A3500.diffSet, Finset.mem_coe, Finset.mem_filter,
      Finset.mem_univ, true_and, Set.mem_setOf_eq]
  constructor
  · intro h n u v
    rw [← Finset.coe_singleton, ← Finset.coe_insert, ← readVariation, ← readDiff, h]
  · intro h n u v
    apply Finset.coe_injective
    rw [readVariation, readDiff, Finset.coe_insert, Finset.coe_singleton, h]

end Sub.S3500s19
