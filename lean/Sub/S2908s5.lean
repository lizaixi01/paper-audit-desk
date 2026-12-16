import Mathlib
import Audit.A2908
import Audit.A2908s5

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2908s5

private lemma B_nk_eq_Bval (n k : ℕ) :
    Audit.A2908.B_nk n k = (Audit.A2908s5.Bval n k : ℂ) := by
  unfold Audit.A2908.B_nk Audit.A2908s5.Bval
  rw [Audit.A2908.y1_eq_sum]
  have hfac : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  rw [← mul_assoc, mul_inv_cancel₀ hfac, one_mul]
  push_cast
  refine Finset.sum_congr rfl fun j _ => ?_
  simp

private lemma eq_rat_iff_complex (a b : ℚ) : (a : ℂ) = (b : ℂ) ↔ a = b :=
  Rat.cast_inj

theorem solution : Audit.A2908.claim_5 ↔ Audit.A2908s5.claim_1 := by
  constructor
  · intro h d hd m hm k
    have hspec := h d k (fun i => m i.1) hd hm
    simp only [Fin.val_castSucc] at hspec
    rw [Fin.sum_univ_eq_sum_range (fun v => (m v : ℂ) * Audit.A2908.B_nk (d - v) k)] at hspec
    simp_rw [B_nk_eq_Bval] at hspec
    apply (eq_rat_iff_complex _ _).mp
    push_cast
    exact hspec
  · intro h d k m hd hm
    let m' : ℕ → ℚ := fun i => if hi : i < d + 1 then m ⟨i, hi⟩ else 0
    have hm' : m' 0 ≠ 0 := by
      dsimp [m']
      simpa [Nat.succ_pos d] using hm
    have hspec := h d hd m' hm' k
    have hC := (eq_rat_iff_complex _ _).mpr hspec
    push_cast at hC
    calc ∑ v : Fin d, (m v.castSucc : ℂ) * Audit.A2908.B_nk (d - v.1) k
        = ∑ v : Fin d, (m' v.1 : ℂ) * Audit.A2908.B_nk (d - v.1) k := by
          refine Finset.sum_congr rfl fun v _ => ?_
          simp [m']
          left
          rfl
      _ = ∑ v ∈ Finset.range d, (m' v : ℂ) * Audit.A2908.B_nk (d - v) k :=
          Fin.sum_univ_eq_sum_range (fun v => (m' v : ℂ) * Audit.A2908.B_nk (d - v) k) d
      _ = ∑ v ∈ Finset.range d, (m' v : ℂ) * (Audit.A2908s5.Bval (d - v) k : ℂ) := by
          simp_rw [B_nk_eq_Bval]
      _ = (2 : ℂ) ^ ((k : ℤ) - (d : ℤ)) * (Nat.choose k d : ℂ) := hC

end Sub.S2908s5
