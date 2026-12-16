import Audit.A4421
import Audit.A4421s6

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S5154

open Filter Asymptotics Audit.A4421s6

theorem cubeToSq {r : ℕ → ℕ} (h : (fun n => (r n : ℝ)) =o[atTop]
    (fun n => (n : ℝ) ^ (1/3 : ℝ))) :
    (fun n => (r n : ℝ)) =o[atTop] (fun n => (n : ℝ) ^ (1/2 : ℝ)) := by
  apply IsLittleO.of_bound
  intro c hc
  filter_upwards [h.def hc,eventually_ge_atTop 1] with n t i
  refine t.trans (mul_le_mul_of_nonneg_left ?_ hc.le)
  simp only [Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast i) (by norm_num)

theorem liftR {r : ℕ → ℕ} {b : ℝ} (hb : 0 < b)
    (h : (fun n => (r n : ℝ)) =o[atTop] (fun n => (n : ℝ) ^ b)) :
    (fun n => ((max 1 (r n) : ℕ) : ℝ)) =o[atTop] (fun n => (n : ℝ) ^ b) := by
  have g : (fun _ : ℕ => (1 : ℝ)) =o[atTop] (fun n => (n : ℝ) ^ b) := by
    apply isLittleO_const_left.mpr
    right
    simpa only [Function.comp_def,Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
      using (tendsto_rpow_atTop hb).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  apply IsLittleO.of_bound
  intro c hc
  filter_upwards [g.def hc,h.def hc] with n l k
  rcases le_total 1 (r n) with e|e
  · simpa only [max_eq_right e] using k
  simpa only [max_eq_left e,Nat.cast_one] using l

theorem solution : Audit.A4421.claim_6 ↔ Audit.A4421s6.claim_1 := by
  constructor
  · intro h r _
    exact ⟨fun g => (h r g).1,fun g => (h r (cubeToSq g)).2 g⟩
  intro h r u
  have h' := h (fun n => max 1 (r n)) (Eventually.of_forall fun _ => Nat.lt_of_lt_of_le
    Nat.zero_lt_one (le_max_left _ _))
  constructor
  · have p := h'.1 (liftR (by norm_num) u)
    apply IsLittleO.of_bound
    intro c hc
    filter_upwards [p.def hc] with n s
    rcases Nat.eq_zero_or_pos (r n) with z|z
    · simp only [z,Nat.sub_zero,sub_self,norm_zero]
      exact mul_nonneg hc.le (norm_nonneg _)
    simpa only [max_eq_right (show 1 ≤ r n from z),starSize,away] using s
  intro g
  have p := h'.2 (liftR (by norm_num) g)
  apply IsLittleO.of_bound
  intro c hc
  filter_upwards [p.def hc] with n s
  rcases Nat.eq_zero_or_pos (r n) with z|z
  · simp [z]
  simpa only [max_eq_right (show 1 ≤ r n from z),starSize,away] using s

end Sub.S5154
