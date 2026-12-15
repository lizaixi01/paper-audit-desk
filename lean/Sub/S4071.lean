import Audit.A4011
import Audit.A4011s15

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S4071

open Audit.A4011 Audit.A4011s15
open scoped Classical Topology
open Filter Finset


open Real

theorem term_growth {x y a r : ℝ} (ha : 2*r < a) (hr : 1 ≤ r)
    (hx : 1 ≤ x) (hy : x ≤ y) (hd : y-x ≤ 2*r) (hc : y ≤ (a+1)^2) :
    |y * log y - x * log x| ≤ 6*a + 4*r*log r := by
  have hxp : 0 < x := by linarith
  have hxy : 0 < y := by linarith
  have hap : 0 < a+1 := by linarith
  have hrp : 0 < r := by linarith
  have hb₀ := log_nonneg hx
  have hb₁ := log_le_log hxp hy
  have hb₂ := log_le_log hxy hc
  rw [log_pow] at hb₂
  norm_num at hb₂
  have hb₃ : r * log (a+1) ≤ r * log r + (a+1) - r := by
    have h := log_le_sub_one_of_pos (div_pos hap hrp)
    rw [log_div hap.ne' hrp.ne'] at h
    have e := mul_le_mul_of_nonneg_left h hrp.le
    rw [mul_sub,mul_sub,mul_div_cancel₀ _ hrp.ne'] at e
    linarith
  have hb₄ : x * (log y - log x) ≤ y-x := by
    have h := log_le_sub_one_of_pos (div_pos hxy hxp)
    rw [log_div hxy.ne' hxp.ne'] at h
    have e := mul_le_mul_of_nonneg_left h hxp.le
    rw [mul_sub x _ 1,mul_div_cancel₀ _ hxp.ne',mul_one] at e
    exact e
  have hv := mul_le_mul hd hb₂ (hb₀.trans hb₁) (by positivity)
  rw [abs_of_nonneg (sub_nonneg.mpr (mul_le_mul hy hb₁ hb₀ hxy.le))]
  linarith

theorem next_odd_transfer {a r : ℝ} (ha : 2*r+1 ≤ a) (hr : 1 ≤ r) :
    |rivoalF (a+1) r - rivoalF a r| ≤ 19*a + 12*r*log r := by
  have h₀ : 2*r < a := by linarith
  have hp : 0 < a := by linarith
  have hv : 0 ≤ r*a := by positivity
  have hbig := mul_le_mul_of_nonneg_right (show r ≤ a by linarith) hp.le
  have h₁ := term_growth h₀ hr (show 1 ≤ r*a+a-r by linarith)
    (show r*a+a-r ≤ r*(a+1)+(a+1)-r by linarith) (by linarith) (by nlinarith)
  have h₂ := term_growth h₀ hr (show 1 ≤ r*a+r by linarith)
    (show r*a+r ≤ r*(a+1)+r by linarith) (by linarith) (by nlinarith)
  have h₃ := term_growth h₀ hr (show 1 ≤ a-2*r by linarith)
    (show a-2*r ≤ (a+1)-2*r by linarith) (by linarith) (by nlinarith)
  have hlog := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
  have hpos := log_nonneg (by norm_num : (1:ℝ) ≤ 2)
  rw [abs_le] at h₁ h₂ h₃ ⊢
  unfold rivoalF
  constructor <;> linarith

theorem solution : Audit.A4011.claim_15 ↔ Audit.A4011s15.claim_1 := by
  constructor
  · rintro ⟨C,D,E,A,R,hC,hD,hE,h⟩
    refine ⟨C+D+E,by positivity,max A R,?_⟩
    intro a r ha hr _ _ hr₁ he
    obtain ⟨h₁,h₂⟩ := h a r (le_trans (le_max_left _ _) ha) (le_trans (le_max_right _ _) hr) he
    have hl := Real.log_nonneg (show 1 ≤ (r:ℝ) by exact_mod_cast hr₁)
    constructor
    · apply h₁.trans
      calc
        _ ≤ (C+D+E)*a + (C+D+E)*r*Real.log r := by gcongr <;> linarith
        _ = _ := by ring
    · apply h₂.trans
      rw [← mul_assoc]
      gcongr
      linarith
  · rintro ⟨C,hC,N,h⟩
    refine ⟨3*C+40,3*C+40,C,max N 3,max N 1,by positivity,by positivity,hC,?_⟩
    intro a r ha hr hlt
    obtain ⟨ha,h₁⟩ := max_le_iff.mp ha
    obtain ⟨hr,hr₁⟩ := max_le_iff.mp hr
    have hy : (1:ℝ) ≤ r := by exact_mod_cast hr₁
    have hx : 2*(r:ℝ)+1 ≤ a := by exact_mod_cast hlt
    have hp := Real.log_nonneg hy
    have hq : Real.log r ≤ (a:ℝ) := by
      linarith [Real.log_le_sub_one_of_pos (by linarith : (0:ℝ)<r)]
    have hd : 0 ≤ (r:ℝ)*Real.log r := by positivity
    have hca : 0 ≤ C*a := by positivity
    have hcr : 0 ≤ C*((r:ℝ)*Real.log r) := by positivity
    by_cases odd : Odd a
    · obtain ⟨h₂,h₃⟩ := h a r ha hr h₁ odd hr₁ hlt
      unfold entropyF at h₂
      unfold growthG at h₃
      unfold rivoalF rivoalG
      constructor <;> linarith
    have odd' : Odd (a+1) := by
      rw [Nat.odd_iff] at odd ⊢
      omega
    obtain ⟨h₂,h₃⟩ := h (a+1) r (by omega) hr (by omega) odd' hr₁ (by omega)
    change |rivoalF (↑(a+1 : ℕ)) r - _| ≤ _ at h₂
    change |rivoalG (↑(a+1 : ℕ)) r - _| ≤ _ at h₃
    push_cast at h₂ h₃
    have hx' := next_odd_transfer hx hy
    have hf : (3:ℝ) ≤ a := by exact_mod_cast h₁
    have hC' := mul_le_mul_of_nonneg_left hf hC.le
    constructor
    · rw [abs_le] at h₂ hx' ⊢
      constructor <;> linarith
    · rw [show rivoalG a r - (1 + Real.log 2) * a =
          rivoalG (a+1) r - (1 + Real.log 2) * (a+1) by unfold rivoalG; ring,mul_assoc]
      exact h₃

end Sub.S4071
