import Mathlib
import Audit.A3254
import Audit.A3254s15

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3254s15

-- The final check returned no verdict. Verification remains incomplete.

private theorem product_bound (a b l : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hl : 0 ≤ l)
    (h : a * l < b ^ 2) :
    a * l ≤ a ^ ((3 : ℝ) / 4) * b ^ ((1 : ℝ) / 2) * l ^ ((3 : ℝ) / 4) := by
  have hx := mul_nonneg ha hl
  calc
    a * l = (a * l) ^ ((3 : ℝ) / 4) * (a * l) ^ ((1 : ℝ) / 4) := by
      rw [← Real.rpow_add_of_nonneg hx (by norm_num) (by norm_num),
        show (3 : ℝ) / 4 + 1 / 4 = 1 by norm_num, Real.rpow_one]
    _ ≤ (a * l) ^ ((3 : ℝ) / 4) * (b ^ 2) ^ ((1 : ℝ) / 4) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hx h.le (by norm_num))
        (Real.rpow_nonneg hx _)
    _ = _ := by
      rw [Real.mul_rpow ha hl, ← Real.rpow_natCast, ← Real.rpow_mul hb,
        show ((2 : ℕ) : ℝ) * (1 / 4) = 1 / 2 by norm_num]
      exact mul_right_comm _ _ _

private theorem bounds_iff (i a b l : ℕ) :
    (i ≤ a * l ∧
      ((a : ℝ) * l < (b : ℝ) ^ 2 →
        (i : ℝ) ≤ (a : ℝ) ^ ((3 : ℝ) / 4) * (b : ℝ) ^ ((1 : ℝ) / 2) * (l : ℝ) ^ ((3 : ℝ) / 4))) ↔
    (i ≤ a * l ∧
      (b ^ 2 > a * l →
        (i : ℝ) ≤ (a : ℝ) * l ∧
        (a : ℝ) * l ≤ (a : ℝ) ^ ((3 : ℝ) / 4) * (b : ℝ) ^ ((1 : ℝ) / 2) * (l : ℝ) ^ ((3 : ℝ) / 4))) := by
  constructor
  · intro h
    refine ⟨h.1, fun ht => ⟨?_, ?_⟩⟩
    · exact_mod_cast h.1
    · apply product_bound _ _ _ (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      exact_mod_cast ht
  · intro h
    refine ⟨h.1, fun ht => ?_⟩
    have hb := h.2 (by exact_mod_cast ht)
    exact hb.1.trans hb.2

private theorem count_eq {F : Type} [Field F] (P : Finset (F × F))
    (L : Finset (Set (F × F))) :
    Audit.A3254.incidences F P L = Audit.A3254s15.IncidenceCount P L := by
  unfold Audit.A3254.incidences Audit.A3254s15.IncidenceCount
  rw [← Nat.card_coe_set_eq]
  rfl

theorem solution : Audit.A3254.claim_15 ↔ Audit.A3254s15.claim_1 := by
  constructor
  · intro h F inst A B L hline hnv
    apply (bounds_iff _ A.card B.card L.card).mp
    rw [← count_eq]
    exact h F A B L (fun l hl => ⟨hline l hl, hnv l hl⟩)
  · intro h F inst A B L hL
    rw [count_eq]
    apply (bounds_iff _ A.card B.card L.card).mpr
    exact h A B L (fun l hl => (hL l hl).1) (fun l hl => (hL l hl).2)

end Sub.S3254s15
