import Audit.A4011
import Audit.A4011s3

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S4305

open Audit.A4011 Audit.A4011s3
open scoped Classical Topology
open Filter Finset

open Polynomial

theorem series_id (a b n : ℕ) (z : ℂ) :
    (∑' k : ℕ, padeSeries a b n k * (z⁻¹)^k) = nikishinApproximation a b n z := by
  unfold nikishinApproximation
  refine tsum_congr fun k => ?_
  unfold padeSeries
  rw [show Icc 1 n = Ico 1 (n+1) by ext; simp,prod_Ico_eq_prod_range, Nat.add_sub_cancel]
  simp [add_comm,add_assoc]

theorem transfer_pade (h : Audit.A4011s3.claim_1) : Audit.A4011.claim_3 := by
  intro a b n hb hba
  obtain ⟨Q,hq,hs,H,hH,hE⟩ := h a b n hb hba
  have hf (z : ℂ) : nikishinLinearForm a Q z = padeForm a Q z := by
    simp only [nikishinLinearForm,padeForm,one_div,nikL,rivoalPolylogComplex]
  refine ⟨Q,?_,?_,?_,?_⟩
  · intro i hi
    have hh := (mem_Icc.mp hi)
    exact natDegree_le_of_degree_le (by simpa only [ite_eq_left hh] using hq i (hh.2.trans hba))
  · intro i hi hne
    have hd := hq i hi
    rw [ite_eq_right (by omega : ¬(1 ≤ i ∧ i ≤ b)),degree_lt_iff_coeff_zero] at hd
    split
    · rename_i hn
      subst n
      ext t
      rw [hd _ (by omega),coeff_zero]
    · exact natDegree_le_iff_coeff_eq_zero.mpr (fun m hm => hd m (by omega))
  · intro z hz
    rw [hf, ← series_id, (hs z hz).tsum_eq]
  · have hc : ∀ᶠ w in 𝓝 (0 : ℂ), ‖H w‖ < ‖H 0‖+1 :=
      hH.continuousAt.norm.eventually (gt_mem_nhds (by simp))
    obtain ⟨δ,hδ,hp⟩ := Metric.eventually_nhds_iff.mp (hc.and (eventually_nhdsWithin_iff.mp hE))
    refine ⟨‖H 0‖+1,δ⁻¹+2,by positivity,by have := inv_pos.mpr hδ; linarith,?_⟩
    intro z hz
    have hl : δ⁻¹ < ‖z‖ := by linarith
    have hn : z ≠ 0 := norm_pos_iff.mp ((inv_pos.mpr hδ).trans hl)
    have hd : dist z⁻¹ 0 < δ := by
      rw [dist_zero_right,norm_inv]
      exact (inv_lt_comm₀ (norm_pos_iff.mpr hn) hδ).mpr hl
    obtain ⟨h₁,h₂⟩ := hp hd
    specialize h₂ (show z⁻¹ ≠ 0 from inv_ne_zero hn)
    rw [inv_inv] at h₂
    rw [hf,h₂,norm_mul,norm_pow,norm_inv,inv_pow,
      show 1 - (a:ℤ)*n-b = -((a*n+b-1:ℕ):ℤ) by
        rw [Nat.cast_sub (by omega : 1 ≤ a*n+b)]
        push_cast
        ring,zpow_neg,zpow_natCast,mul_comm]
    exact mul_le_mul_of_nonneg_right h₁.le (by positivity)

open FormalMultilinearSeries

theorem early_zero (a b n k : ℕ) (h : k < a*n+b-1) :
    padeSeries a b n k = 0 := by
  unfold padeSeries
  rw [prod_eq_zero (mem_range.mpr h) (sub_self _),zero_div]

theorem bound_coefficient (a b n k : ℕ) : ‖padeSeries a b n k‖ ≤ 1 := by
  by_cases h : k < a*n+b-1
  · simp [early_zero a b n k h]
  let x : ℝ := k+1
  have hx : 1 ≤ x := by unfold x; simp
  have u : (∏ j ∈ range (a*n+b-1), ‖(k:ℂ)-j‖) ≤ x^(a*n+b-1) := by
    calc
      _ ≤ ∏ _j ∈ range (a*n+b-1), x := by
        apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
        intro j hj
        have hjk : (j:ℝ) ≤ k := by exact_mod_cast (show j ≤ k by have := mem_range.mp hj;omega)
        rw [← Complex.ofReal_natCast k, ← Complex.ofReal_natCast j, ← Complex.ofReal_sub,
          Complex.norm_of_nonneg (sub_nonneg.mpr hjk)]
        unfold x
        linarith [(Nat.cast_nonneg (α := ℝ) j)]
      _ = _ := by simp
  have l : x^(a*n) ≤ (∏ j ∈ Icc 1 n, ‖((k:ℂ)+j)^a‖) := by
    calc
      _ = ∏ _j ∈ Icc 1 n, x^a := by simp [pow_mul]
      _ ≤ _ := by
        apply Finset.prod_le_prod₀ (fun _ _ => pow_nonneg (by linarith) _)
        intro j hj
        rw [norm_pow,← Complex.ofReal_natCast k,← Complex.ofReal_natCast j,
          ← Complex.ofReal_add,Complex.norm_of_nonneg (by positivity)]
        exact pow_le_pow_left₀ (by linarith) (add_le_add_right (by exact_mod_cast (mem_Icc.mp hj).1) _) _
  have l' : x^b ≤ ‖((k:ℂ)+n+1)^b‖ := by
    rw [norm_pow,← Complex.ofReal_natCast k,← Complex.ofReal_natCast n,← Complex.ofReal_add,
      ← Complex.ofReal_one,← Complex.ofReal_add,Complex.norm_of_nonneg (by positivity)]
    apply pow_le_pow_left₀ (by linarith)
    unfold x
    linarith [(Nat.cast_nonneg (α := ℝ) n)]
  have m := mul_le_mul l l' (pow_nonneg (by linarith) _) (by positivity)
  rw [← pow_add] at m
  rw [padeSeries,norm_div,norm_mul,norm_prod,norm_prod]
  exact (div_le_one (lt_of_lt_of_le (pow_pos (by linarith : 0 < x) _) m)).mpr
    (u.trans ((pow_le_pow_right₀ hx (Nat.sub_le _ _)).trans m))

theorem conv (a b n : ℕ) (w : ℂ) (hw : ‖w‖ < 1) :
    Summable fun k => padeSeries a b n k * w^k := by
  apply Summable.of_norm_bounded (summable_geometric_of_lt_one (norm_nonneg w) hw)
  intro k
  rw [norm_mul,norm_pow]
  exact mul_le_of_le_one_left (by positivity) (bound_coefficient ..)

theorem analytic_tail (a b n m : ℕ) :
    AnalyticAt ℂ (fun w : ℂ => ∑' k, padeSeries a b n (k+m) * w^k) 0 := by
  let c (k : ℕ) := padeSeries a b n (k+m)
  let p := ofScalars ℂ c
  have h : (1:ENNReal) ≤ p.radius := by
    simpa using p.le_radius_of_bound 1 (r := 1) (fun k => by
      simp only [p,ofScalars_norm,NNReal.coe_one,one_pow,mul_one]
      exact bound_coefficient ..)
  have g : AnalyticAt ℂ (ofScalarsSum c : ℂ → ℂ) 0 :=
    (p.hasFPowerSeriesOnBall (zero_lt_one.trans_le h)).analyticAt
  simpa only [ofScalarsSum_eq_tsum,smul_eq_mul,c] using g

theorem transfer_reverse (h : Audit.A4011.claim_3) : Audit.A4011s3.claim_1 := by
  intro a b n hb hba
  obtain ⟨Q,hi,lo,identity,_⟩ := h a b n hb hba
  have hf (z : ℂ) : padeForm a Q z = nikishinLinearForm a Q z := by
    simp only [nikishinLinearForm,padeForm,one_div,nikL,rivoalPolylogComplex]
  have formula (z : ℂ) (hz : 1 < ‖z‖) :
      padeForm a Q z = ∑' k, padeSeries a b n k * (z⁻¹)^k := by
    rw [hf,identity z hz,series_id]
  let m := a*n+b-1
  refine ⟨Q,?_,?_,_,analytic_tail a b n m,?_⟩
  · intro i hia
    split
    · rename_i g
      exact degree_le_of_natDegree_le (hi i (mem_Icc.mpr g))
    · rename_i g
      have t := lo i hia (by omega)
      apply (degree_lt_iff_coeff_zero _ _).mpr
      intro k hk
      split at t
      · simp [t]
      · exact coeff_eq_zero_of_natDegree_lt (by omega)
  · intro z hz
    rw [formula z hz]
    exact (conv a b n _ (by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hz)).hasSum
  · filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds (0 : ℂ) (by norm_num : (0:ℝ) < 1)),
      self_mem_nhdsWithin] with w hw hn
    have h1 : ‖w‖ < 1 := by simpa [Metric.mem_ball] using hw
    have h2 : 1 < ‖w⁻¹‖ := by
      rw [norm_inv,one_lt_inv₀ (norm_pos_iff.mpr hn)]
      exact h1
    rw [formula _ h2,inv_inv,← (conv a b n w h1).sum_add_tsum_nat_add m]
    rw [sum_eq_zero (fun i hi' => by rw [early_zero a b n i (mem_range.mp hi'),zero_mul]),zero_add,
      ← tsum_mul_left]
    apply tsum_congr
    intro i
    rw [pow_add]
    ring

theorem solution : Audit.A4011.claim_3 ↔ Audit.A4011s3.claim_1 :=
  ⟨transfer_reverse,transfer_pade⟩

end Sub.S4305
