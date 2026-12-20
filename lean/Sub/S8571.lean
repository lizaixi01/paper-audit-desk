import Audit.A4038
import Audit.A4038s12

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8571

open Audit.A4038 Audit.A4038s12

variable {n m : ℕ}

private theorem fit12 (X : Fin n → Fin m → ℝ) :
    larsFit X = lrFit (fun j i => X i j) := by
  funext b i
  unfold larsFit lrFit
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

private theorem inj12 (X : LX n m) :
    Function.Injective (lrFit X) ↔ ∀ b, lrFit X b = 0 → b = 0 := by
  constructor
  · intro h b hb
    apply h
    rw [hb]
    funext i
    simp [lrFit]
  · intro h a b hab
    apply sub_eq_zero.mp
    apply h
    funext i
    have hi := congrFun hab i
    simpa only [lrFit, Pi.sub_apply, Pi.zero_apply, sub_mul, Finset.sum_sub_distrib]
      using sub_eq_zero.mpr hi

private theorem sign12 (x : ℝ) : larsSign x = lrSign x := by
  rcases lt_trichotomy x 0 with hn | hz | hp
  · simp [larsSign, lrSign, hn, not_lt.mpr hn.le]
  · simp [larsSign, lrSign, hz]
  · simp [larsSign, lrSign, hp, not_lt.mpr hp.le, ne_of_gt hp]

theorem solution : Audit.A4038.claim_12 ↔ Audit.A4038s12.claim_1 := by
  unfold Audit.A4038s12.claim_1
  simp only [larsError, larsNorm, larsCorr, fit12, inj12, sign12, pow_two]
  constructor
  · intro h n m X y t b C hy hx hi ht he hu ha j hj
    have r := h n m (fun j i => X i j) y b t C ⟨hx, hi⟩ hy ⟨ht, he⟩ ⟨hu, ha⟩
    exact ⟨r.1 j hj, r.2 j hj⟩
  · intro h n m X y b t C hx hy hl hc
    have r := h n m (fun i j => X j i) y t b C hy hx.1 hx.2 hl.1 hl.2 hc.1 hc.2
    exact ⟨fun j hj => (r j hj).1, fun j hj => (r j hj).2⟩

end Sub.S8571
