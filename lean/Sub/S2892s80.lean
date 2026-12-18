import Mathlib
import Audit.A2892
import Audit.A2892s80

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2892s80

private theorem quotient_nonzero {n h : ℤ} (hn : 0 < n) (hd : h ∣ n) : n / h ≠ 0 := by
  intro hzero
  have hc := Int.ediv_mul_cancel hd
  rw [hzero, zero_mul] at hc
  exact (ne_of_gt hn) hc.symm

private theorem congruence_iff_dvd (h a b : ℤ) : (a ≡ b [ZMOD h]) ↔ h ∣ a - b := by
  rw [Int.modEq_iff_dvd, ← neg_sub b a, dvd_neg]

private theorem multiplier_iff_dvd (h a b d : ℤ) :
    (∃ ℓ : ℤ, IsCoprime ℓ h ∧ (a ≡ ℓ * d [ZMOD h]) ∧ (b ≡ ℓ [ZMOD h])) ↔
      ∃ ℓ : ℤ, IsCoprime ℓ h ∧ h ∣ a - ℓ * d ∧ h ∣ b - ℓ := by
  apply exists_congr
  intro ℓ
  exact and_congr_right fun _ => and_congr (congruence_iff_dvd h a (ℓ * d))
    (congruence_iff_dvd h b ℓ)

set_option maxHeartbeats 100000 in
theorem solution : Audit.A2892.claim_80 ↔ Audit.A2892s80.claim_1 := by
  constructor
  · intro first n h hh hn hd h24 hcop a b c d hdet
    let A : Audit.A2892.MxM := ⟨a,b,(n/h)*c,d⟩
    have hA : Audit.A2892.mxGamma (n/h) A := ⟨hdet, ⟨c,rfl⟩⟩
    have e := first n h ⟨hn,hh,hd,h24,hcop⟩ A hA
    change ((h ∣ a * (((n/h)*c)/(n/h)) - b*d) ↔
      ∃ l : ℤ, IsCoprime l h ∧ h ∣ a-l*d ∧ h ∣ b-l) at e
    rw [Int.mul_ediv_cancel_left _ (quotient_nonzero hn hd)] at e
    rw [congruence_iff_dvd, multiplier_iff_dvd]
    exact e
  · intro second n h ⟨hn,hh,hd,h24,hcop⟩ ⟨a,b,C,d⟩ ⟨hdet,hdiv⟩
    change (n/h) ∣ C at hdiv
    obtain ⟨c, rfl⟩ := hdiv
    have e := second n h hh hn hd h24 hcop a b c d hdet
    rw [congruence_iff_dvd, multiplier_iff_dvd] at e
    change ((h ∣ a * (((n/h)*c)/(n/h)) - b*d) ↔
      ∃ l : ℤ, IsCoprime l h ∧ h ∣ a-l*d ∧ h ∣ b-l)
    rw [Int.mul_ediv_cancel_left _ (quotient_nonzero hn hd)]
    exact e

end Sub.S2892s80
