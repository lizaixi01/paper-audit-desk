import Mathlib
import Audit.A7299

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8096

open Audit.A7299

open Filter Topology

noncomputable def orbitLog (c z : ℂ) (n : ℕ) :=
  Real.log (max ‖(fc c)^[n] z‖ 1) / 2^n

theorem nextUpper (c z : ℂ) : ‖fc c z‖ ≤ ‖z‖^2 + ‖c‖ := by
  unfold fc
  rw [← Complex.norm_pow]
  exact norm_add_le _ _

theorem nextLower (c z : ℂ) : ‖z‖^2 - ‖c‖ ≤ ‖fc c z‖ := by
  unfold fc
  rw [← Complex.norm_pow]
  simpa only [norm_neg,sub_neg_eq_add] using norm_sub_norm_le (z^2) (-c)

-- Add a vanishing correction to get a decreasing sequence. This
-- establishes convergence of the precise limit used in the question.
theorem orbitConverges (c z : ℂ) : Tendsto (orbitLog c z) atTop (𝓝 (esc c z)) := by
  let R := 1 + ‖c‖
  let b (n : ℕ) := orbitLog c z n + Real.log R / 2^n
  have hr : 1 ≤ R := by unfold R; simp
  have hr' : 0 < R := by linarith
  have hb : Antitone b := by
    apply antitone_nat_of_succ_le
    intro n
    let x := (fc c)^[n] z
    let t := max ‖x‖ 1
    have ht : 1 ≤ t := le_max_right _ _
    have hx : ‖x‖ ≤ t := le_max_left _ _
    have hp : 0 < t := by linarith
    have hs : 1 ≤ t^2 := one_le_pow₀ ht
    have hm : max ‖fc c x‖ 1 ≤ R*t^2 := by
      apply max_le
      · apply (nextUpper _ _).trans
        unfold R
        nlinarith [norm_nonneg c,norm_nonneg x,mul_nonneg (norm_nonneg c) (sub_nonneg.mpr hs)]
      · exact one_le_mul_of_one_le_of_one_le hr hs
    have h := Real.log_le_log (by positivity) hm
    rw [Real.log_mul hr'.ne' (by positivity),Real.log_pow] at h
    norm_num at h
    unfold b orbitLog
    rw [Function.iterate_succ_apply',pow_succ]
    change Real.log (max ‖fc c x‖ 1) / _ + _ ≤ Real.log t / _ + _
    field_simp
    linarith
  have hlow : BddBelow (Set.range b) := by
    refine ⟨0,?_⟩
    rintro _ ⟨n,rfl⟩
    exact add_nonneg (div_nonneg (Real.log_nonneg (le_max_right _ _)) (by positivity))
      (div_nonneg (Real.log_nonneg hr) (by positivity))
  have ht : Tendsto (fun n : ℕ => Real.log R / 2^n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  have h : Tendsto (orbitLog c z) atTop (𝓝 (⨅ n, b n)) := by
    simpa only [b,add_sub_cancel_right,sub_zero] using (tendsto_atTop_ciInf hb hlow).sub ht
  have he : esc c z = ⨅ n, b n := by
    unfold esc
    have eq : (fun n : ℕ => (1/2^n:ℝ)*Real.log (max ‖(fc c)^[n] z‖ 1)) =
        orbitLog c z := by funext n; unfold orbitLog; ring
    rw [eq]
    exact h.limUnder_eq
  rwa [he]

theorem escapeStep (c z : ℂ) : esc c (fc c z) = 2 * esc c z := by
  apply tendsto_nhds_unique (orbitConverges _ _)
  have h := ((orbitConverges c z).comp (tendsto_add_atTop_nat 1)).const_mul (2:ℝ)
  have he : (fun n : ℕ => 2 * orbitLog c z (n+1)) = orbitLog c (fc c z) := by
    funext n
    rw [orbitLog,orbitLog,Function.iterate_succ_apply,pow_succ]
    ring
  exact he ▸ h

theorem escapeIter (c z : ℂ) (n : ℕ) : esc c ((fc c)^[n] z) = 2^n * esc c z := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply',escapeStep,ih,pow_succ]
    ring

theorem escapeUpper {c z : ℂ} {R : ℝ} (hr : 1 ≤ R) (hc : ‖c‖ ≤ R^2) (hz : ‖z‖ ≤ R) :
    esc c z ≤ Real.log R + Real.log 2 := by
  have h (n : ℕ) : Real.log (max ‖(fc c)^[n] z‖ R) + Real.log 2 ≤
      2^n * (Real.log R + Real.log 2) := by
    induction n with
    | zero => simp only [Function.iterate_zero_apply,max_eq_right hz,pow_zero,one_mul,le_refl]
    | succ n ih =>
      let w := (fc c)^[n] z
      let t := max ‖w‖ R
      have ht : R ≤ t := le_max_right _ _
      have hw : ‖w‖ ≤ t := le_max_left _ _
      have h₀ : 0 < R := by linarith
      have h₁ : 0 < t := by linarith
      have hm : max ‖fc c w‖ R ≤ 2*t^2 := by
        apply max_le
        · exact (nextUpper c w).trans (by nlinarith [norm_nonneg w])
        · nlinarith
      have hlog := Real.log_le_log (lt_of_lt_of_le h₀ (le_max_right _ _)) hm
      rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow,Nat.cast_ofNat] at hlog
      rw [Function.iterate_succ_apply',pow_succ]
      change Real.log (max ‖fc c w‖ R) + _ ≤ _
      change Real.log t + _ ≤ _ at ih
      linarith
  apply le_of_tendsto (orbitConverges c z)
  filter_upwards with n
  rw [orbitLog,div_le_iff₀ (by positivity)]
  have h₁ := Real.log_le_log (show 0 < max ‖(fc c)^[n] z‖ 1 by positivity)
    (max_le_max (le_refl _) hr)
  linarith [h n,Real.log_pos (by norm_num : (1:ℝ)<2)]

theorem escapeLower {c z : ℂ} (hz : 2 ≤ ‖z‖) (hc : 2*‖c‖ ≤ ‖z‖^2) :
    Real.log ‖z‖ - Real.log 2 ≤ esc c z := by
  have h (n : ℕ) : ‖z‖ ≤ ‖(fc c)^[n] z‖ ∧
      2^n * (Real.log ‖z‖ - Real.log 2) ≤ Real.log ‖(fc c)^[n] z‖ - Real.log 2 := by
    induction n with
    | zero => simp
    | succ n ih =>
      let w := (fc c)^[n] z
      have hw : ‖z‖ ≤ ‖w‖ := ih.1
      have hp : 0 < ‖w‖ := by linarith
      have h₁ : ‖w‖^2/2 ≤ ‖fc c w‖ := by nlinarith [nextLower c w]
      have hlog := Real.log_le_log (by positivity) h₁
      rw [Real.log_div (by positivity) (by norm_num),Real.log_pow,Nat.cast_ofNat] at hlog
      rw [Function.iterate_succ_apply',pow_succ]
      change ‖z‖ ≤ ‖fc c w‖ ∧ _ ≤ Real.log ‖fc c w‖ - _
      have ih' : _ ≤ Real.log ‖w‖ - Real.log 2 := ih.2
      exact ⟨by nlinarith,by linarith⟩
  apply ge_of_tendsto (orbitConverges c z)
  filter_upwards with n
  rw [orbitLog,le_div_iff₀ (by positivity),max_eq_left (by linarith [(h n).1])]
  linarith [(h n).2,Real.log_pos (by norm_num : (1:ℝ)<2)]

theorem distortion {c z : ℂ} (hz : 2 ≤ ‖z‖) (hc : 2*‖c‖ ≤ ‖z‖^2) :
    Real.log ‖z‖ - Real.log 2 ≤ esc c z ∧ esc c z ≤ Real.log ‖z‖ + Real.log 2 :=
  ⟨escapeLower hz hc,escapeUpper (by linarith) (by linarith [norm_nonneg c]) le_rfl⟩

theorem prove_claim_2 : Audit.A7299.claim_2 := by
  intro c hc
  exact distortion hc.le (by nlinarith)

theorem prove_claim_3 : Audit.A7299.claim_3 := by
  intro c z hc hz
  have hs : 2 * esc c 0 = esc c c := by
    rw [← escapeStep,show fc c 0 = c by simp [fc]]
  have he := Real.exp_le_exp.mpr (prove_claim_2 c hc).1
  rw [← hs,two_mul,Real.exp_add,Real.exp_sub,Real.exp_log (by linarith),
    Real.exp_log (by norm_num)] at he
  have hp : 2 * ‖c‖ ≤ ‖z‖^2 := by nlinarith [Real.exp_pos (esc c 0)]
  exact distortion (by nlinarith [norm_nonneg z]) hp

theorem filledNonempty (c : ℂ) : (filledJulia c).Nonempty := by
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_pow_nat_eq (1-4*c) (show 0 < 2 by decide)
  let w := (1+a)/2
  have hw : fc c w = w := by
    unfold fc w
    linear_combination ha/4
  refine ⟨w,‖w‖,?_⟩
  intro n
  have he : (fc c)^[n] w = w := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply,hw,ih]
  rw [he]

theorem filledNext {c w : ℂ} (hw : w ∈ filledJulia c) : fc c w ∈ filledJulia c := by
  obtain ⟨R,hR⟩ := hw
  exact ⟨R,fun n => by rw [← Function.iterate_succ_apply]; exact hR _⟩

theorem filledBound {c w : ℂ} {B : ℝ} (hb : 5 ≤ B) (hc : ‖c‖ ≤ B^2)
    (hw : w ∈ filledJulia c) : ‖w‖ ≤ B+1 := by
  by_contra! h
  have grow (n : ℕ) : ‖w‖ + n ≤ ‖(fc c)^[n] w‖ := by
    induction n with
    | zero => simp
    | succ n ih =>
      have h₁ : B+1 ≤ ‖(fc c)^[n] w‖ := by linarith [Nat.cast_nonneg (α:=ℝ) n]
      have h₂ : ‖(fc c)^[n] w‖+1 ≤ ‖fc c ((fc c)^[n] w)‖ := by
        refine le_trans ?_ (nextLower c _)
        nlinarith
      rw [Function.iterate_succ_apply',Nat.cast_succ]
      linarith
  obtain ⟨R,hR⟩ := hw
  obtain ⟨k,hk⟩ := exists_nat_gt R
  linarith [grow k,hR k,norm_nonneg w]

theorem juliaNonempty {c : ℂ} {B : ℝ} (hb : 5 ≤ B) (hc : ‖c‖ ≤ B^2) :
    (juliaSet c).Nonempty := by
  refine nonempty_frontier_iff.mpr ⟨filledNonempty c,?_⟩
  intro he
  have hm : ((B+2:ℝ):ℂ) ∈ filledJulia c := by rw [he]; trivial
  have hu := filledBound hb hc hm
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by linarith)] at hu
  linarith

theorem expandedDist (c z w : ℂ) :
    dist (fc c z) (fc c w) ≤ dist z w * (dist z w + 2*‖w‖) := by
  have he : fc c z - fc c w = (z-w)*(z+w) := by unfold fc; ring
  rw [dist_eq_norm,he,norm_mul,dist_eq_norm]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  have h₁ : ‖z‖ ≤ ‖z-w‖ + ‖w‖ := by linarith [norm_sub_norm_le z w]
  linarith [norm_add_le z w]

-- Until the last step the admitted error is at most B/15. The orbit
-- of w remains in the disk of radius B+1, giving a factor of 3B.
theorem shadowOrbit {c z w : ℂ} {B : ℝ} (hb : 5 ≤ B) (hc : ‖c‖ ≤ B^2)
    (hw : w ∈ filledJulia c) (n : ℕ) (hd : dist z w * (3*B)^n ≤ B^2/5) :
    ‖(fc c)^[n] z‖ ≤ B^2 := by
  have h₀ : 0 < B := by linarith
  induction n generalizing z w with
  | zero =>
    rw [pow_zero,mul_one,dist_eq_norm] at hd
    rw [Function.iterate_zero_apply]
    nlinarith [filledBound hb hc hw,norm_sub_norm_le z w]
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    apply ih (filledNext hw)
    have ht : 3*B ≤ (3*B)^(n+1) := by
      exact le_self_pow₀ (by linarith) (by omega)
    have hy : dist z w ≤ B/15 := by
      have hh := (mul_le_mul_of_nonneg_left ht (dist_nonneg (x:=z) (y:=w))).trans hd
      exact le_of_mul_le_mul_right (by nlinarith : dist z w * B ≤ B/15 * B) h₀
    have hh : dist (fc c z) (fc c w) ≤ dist z w * (3*B) :=
      (expandedDist c z w).trans (mul_le_mul_of_nonneg_left
        (by linarith [filledBound hb hc hw]) dist_nonneg)
    apply (mul_le_mul_of_nonneg_right hh (show 0 ≤ (3*B)^n by positivity)).trans
    rwa [mul_assoc,← pow_succ']

theorem nearFilled {c z w : ℂ} {R : ℝ} (hr : 25 ≤ R) (hc : ‖c‖ ≤ R)
    (hw : w ∈ filledJulia c) (n : ℕ) (hd : dist z w * (3 * Real.sqrt R)^n ≤ R/5) :
    esc c z ≤ 1 / 2^n * (Real.log R + Real.log 2) := by
  have he := Real.sq_sqrt (show 0 ≤ R by linarith)
  have hb : 5 ≤ Real.sqrt R := by nlinarith [Real.sqrt_nonneg R]
  have hy := shadowOrbit hb (hc.trans_eq he.symm) hw n (by rwa [he])
  rw [he] at hy
  have hu := escapeUpper (R:=R) (by linarith) (by nlinarith : ‖c‖ ≤ R^2) hy
  rw [escapeIter] at hu
  rw [one_div,← div_eq_inv_mul,le_div_iff₀ (by positivity),mul_comm]
  exact hu

theorem prove_claim_4 : Audit.A7299.claim_4 := by
  intro c hc n hn z hz
  have hp : 0 < ‖c‖ := by linarith
  have hs := Real.sq_sqrt hp.le
  have hb : 5 ≤ Real.sqrt ‖c‖ := by nlinarith [Real.sqrt_nonneg ‖c‖]
  have hj := juliaNonempty (c:=c) hb hs.ge
  obtain ⟨u,hu,hu'⟩ := (Metric.infDist_lt_iff hj).mp hz
  have hd := (Metric.infDist_le_dist_of_mem (x:=z)
    (show u ∈ closure (filledJulia c) from hu.1)).trans_lt hu'
  rw [Metric.infDist_closure] at hd
  obtain ⟨w,hw,hd'⟩ := (Metric.infDist_lt_iff (filledNonempty c)).mp hd
  have he : ‖c‖ ^ (((n:ℝ)-2)/2) = (Real.sqrt ‖c‖)^n / ‖c‖ := by
    rw [show ((n:ℝ)-2)/2 = 1/2*(n:ℝ)-1 by ring,Real.rpow_sub_one hp.ne',
      Real.rpow_mul_natCast hp.le,Real.sqrt_eq_rpow]
  rw [he] at hd'
  constructor
  · apply nearFilled hc le_rfl hw
    rw [mul_pow]
    have hsp : 0 < Real.sqrt ‖c‖ := by linarith
    field_simp at hd' ⊢
    linarith
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    rw [Nat.succ_sub_one,pow_succ]
    have hl := Real.log_lt_log (by norm_num : (0:ℝ)<2) (show 2 < ‖c‖ by linarith)
    field_simp
    linarith

theorem scaleChoice {r : ℝ} (hr : 0 < r) (hu : r < 1/4) :
    ∃ n : ℕ, (n:ℝ) ≤ 3*Real.log (1/r) ∧ 2 ≤ r*2^n := by
  let t := Real.log (1/r)
  have ht : 2*Real.log 2 ≤ t := by
    have hh := Real.log_le_log (by norm_num : (0:ℝ)<2^2)
      (show (2:ℝ)^2 ≤ 1/r by rw [le_div_iff₀ hr]; linarith)
    rwa [Real.log_pow,Nat.cast_ofNat] at hh
  have h₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ht' : 0 < t := by linarith
  let n := ⌊3*t⌋₊
  refine ⟨n,Nat.floor_le (by positivity : 0 ≤ 3*t),?_⟩
  rw [mul_comm,← div_le_iff₀ hr,← Real.log_le_log_iff (by positivity) (by positivity),
    Real.log_div (by norm_num) hr.ne',Real.log_pow]
  have he : t = -Real.log r := by unfold t; rw [one_div,Real.log_inv]
  have hn : 3*t < (n:ℝ)+1 := Nat.lt_floor_add_one _
  have hb : 0 ≤ 3*Real.log 2-2 := by linarith [Real.log_two_gt_d9]
  nlinarith only [ht,he,mul_nonneg ht'.le hb,mul_lt_mul_of_pos_right hn h₂]

theorem prove_claim_5 : Audit.A7299.claim_5 := by
  intro L hL r hr hu c z hz
  let R := max ‖c‖ L
  have hc : ‖c‖ ≤ R := le_max_left _ _
  have hl : L ≤ R := le_max_right _ _
  have hp : 0 < R := by linarith
  have h₂ : 1 ≤ R := by linarith
  obtain ⟨n,hn,hb⟩ := scaleChoice hr hu
  obtain ⟨w,hw,hd⟩ := (Metric.infDist_lt_iff (filledNonempty c)).mp hz
  have hs : 3 * Real.sqrt R ≤ R := by nlinarith [Real.sq_sqrt hp.le]
  have hpow : (3*Real.sqrt R)^n ≤ R^(3*Real.log (1/r)) := by
    apply (pow_le_pow_left₀ (by positivity) hs n).trans
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le h₂ hn
  have hdist : dist z w * (3*Real.sqrt R)^n ≤ R/5 := by
    apply (mul_le_mul_of_nonneg_left hpow dist_nonneg).trans
    have ht : dist z w * R^(3*Real.log (1/r)) < 1 := (lt_div_iff₀ (by positivity)).mp hd
    linarith
  apply (nearFilled (by linarith : 25 ≤ R) hc hw n hdist).trans
  rw [one_div,← div_eq_inv_mul,div_le_iff₀ (by positivity)]
  have hlog := Real.log_le_log (by norm_num : (0:ℝ)<2) (by linarith : 2 ≤ R)
  nlinarith [mul_le_mul_of_nonneg_right hb (Real.log_nonneg h₂)]

end Sub.S8096
