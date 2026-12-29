import Mathlib
import Audit.A3551
import Audit.A3551s9

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3551s9

open Audit.A3551 Audit.A3551s9

private theorem topRank {n j : ℕ} (φ : Fin j × Bool ↪ Fin n) :
    shadow j j n (octExtend j j n φ ∅) = octVec j n φ := by
  funext e
  unfold shadow
  rw [Fintype.sum_eq_single e]
  · simp only [subset_refl, if_true, octExtend, Finset.union_empty, octVec]
  · intro f hf
    exact if_neg (fun h => hf (Subtype.ext (Finset.eq_of_subset_of_card_le h
      (le_of_eq (f.property.trans e.property.symm))).symm))

theorem solution : Audit.A3551.claim_9 ↔ Audit.A3551s9.claim_1 := by
  constructor
  · intro h n q r j _ _ hj hjq φ hi Y hy hd
    exact h q j n hj hjq ⟨φ, hi⟩ Y hy (Finset.disjoint_left.mpr hd)
  · intro h q j n hj hjq φ Y hy hd
    rcases hjq.eq_or_lt with e | hlt
    · subst q
      have he : Y = ∅ := Finset.card_eq_zero.mp (hy.trans (Nat.sub_self _))
      rw [he]
      exact topRank φ
    · exact h n q j j hj hlt hj hjq φ φ.injective Y hy (fun _ hv => Finset.disjoint_left.mp hd hv)

end Sub.S3551s9
