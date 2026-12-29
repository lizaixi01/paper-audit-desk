import Mathlib
import Audit.A10265
import Audit.A10265s21

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10265s21

open Audit.A10265 Audit.A10265s21 Filter Topology

theorem scale_ratio {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    Tendsto (fun e : ℝ => Real.log (r/e) / Real.log (s/e)) (𝓝[>] 0) (𝓝 1) := by
  have b : Tendsto (fun e : ℝ => Real.log (s/e)) (𝓝[>] 0) atTop := by
    simp only [div_eq_mul_inv]
    exact Real.tendsto_log_atTop.comp (tendsto_inv_nhdsGT_zero.const_mul_atTop hs)
  have w := (tendsto_const_nhds (x := Real.log r - Real.log s)).div_atTop b
  have v := w.add_const 1
  rw [zero_add] at v
  apply v.congr'
  filter_upwards [self_mem_nhdsWithin, b.eventually (eventually_gt_atTop 0)] with e he h
  have he' : e ≠ 0 := ne_of_gt he
  have h' : Real.log (s/e) ≠ 0 := ne_of_gt h
  field_simp
  rw [Real.log_div hr.ne' he', Real.log_div hs.ne' he']
  ring

theorem time_ratio {r s t : ℝ} (ht : 0 < t) (hs : 0 < s) (hr : s < r)
    (a : Tendsto (fun e => times t r e (r-e) / (t/r*Real.log (r/e))) (𝓝[>] 0) (𝓝 1))
    (b : Tendsto (fun e => times t s e (s-e) / (t/s*Real.log (s/e))) (𝓝[>] 0) (𝓝 1)) :
    Tendsto (fun e => times t r e (r-e) / times t s e (s-e)) (𝓝[>] 0) (𝓝 (s/r)) := by
  have hr' := lt_trans hs hr
  have l := ((a.div b one_ne_zero).mul (scale_ratio hr' hs)).mul_const (s/r)
  simp only [div_one,one_mul] at l
  apply l.congr'
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hs)] with e he h
  have h1 : 0 < e := he
  have h2 : e < s := h
  have h3 := Real.log_pos ((one_lt_div h1).mpr h2)
  have h4 := Real.log_pos ((one_lt_div h1).mpr (lt_trans h2 hr))
  change (times t r e (r-e) / (t/r*Real.log (r/e))) /
          (times t s e (s-e) / (t/s*Real.log (s/e))) *
          (Real.log (r/e) / Real.log (s/e)) * (s/r) = _
  rw [div_div_div_comm]
  field_simp

theorem cutoff_bound {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (a : Tendsto (fun e => times t s e (s-e) / (t/s*Real.log (s/e))) (𝓝[>] 0) (𝓝 1)) :
    ∃ C e₀ : ℝ, 0 < C ∧ 0 < e₀ ∧ ∀ e : ℝ, 0 < e → e < e₀ → 2*e < s →
      |times t s e (s-e)| ≤ C * (t/s) * Real.log (s/e) := by
  have h := a.abs.eventually_lt_const (show |(1:ℝ)| < 2 by norm_num)
  obtain ⟨e₀, he₀, hw⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp h
  refine ⟨2,e₀,by norm_num,he₀,?_⟩
  intro e h1 h2 h3
  have v : 0 < t/s * Real.log (s/e) :=
    mul_pos (div_pos ht hs) (Real.log_pos ((one_lt_div h1).mpr (by linarith)))
  have he : |times t s e (s-e) / (t/s * Real.log (s/e))| < 2 := hw ⟨h1,h2⟩
  rw [abs_div,abs_of_pos v] at he
  rw [mul_assoc]
  exact ((div_lt_iff₀ v).mp he).le


theorem probe (g : Audit.A10265s21.claim_1) (t s r : ℝ)
    (ht : 0 < t) (hs : 0 < s) (hr : s < r) :
    Tendsto (fun e => times t s e (s-e) / (t/s*Real.log (s/e))) (𝓝[>] 0) (𝓝 1) ∧
    (∀ᶠ e in 𝓝[>] (0:ℝ), times t r e (r-e) < times t s e (s-e)) := by
  let x : Fin 2 → Fin 2 → ℝ := fun i j => if i = j then 1 else 0
  let σ : Fin 2 → ℝ := fun i => if i = 0 then r else s
  let y : Fin 2 → Fin 2 → ℝ := fun i j => if i = j then σ j else 0
  have whitened : inputCorrelation 2 2 x = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [inputCorrelation, Fin.sum_univ_two,x,Matrix.one_apply]
  have svd : HasOrderedSVD 2 2 (inputOutputCorrelation 2 2 2 x y) σ := by
    refine ⟨?_,?_,1,1,by simp [IsOrthogonalMatrix],by simp [IsOrthogonalMatrix],?_⟩
    · intro i j
      fin_cases i <;> fin_cases j <;> simp [σ,hr.le]
    · intro i
      fin_cases i <;> simp [σ,hs.le,(hs.trans hr).le]
    · rw [Matrix.one_mul,Matrix.transpose_one,Matrix.mul_one]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [inputOutputCorrelation, Fin.sum_univ_two,x,y,σ,singularDiagonal]
  obtain ⟨lim,ord⟩ := g 2 2 2 2 x y σ t (by decide) (by decide) (by decide) (by decide) whitened svd ht
  constructor
  · have h := lim 1 (by decide) (show 0 < s from hs)
    rw [nhdsWithin_Ioo_eq_nhdsGT (half_pos (show 0 < σ 1 from hs))] at h
    exact h
  · obtain ⟨δ,hδ,_,h⟩ := (ord 0 1 (by decide) (by decide) hs hr).1
    exact mem_nhdsGT_iff_exists_Ioo_subset.mpr ⟨δ,hδ,fun _ he => h _ he.1 he.2⟩

theorem solution : Audit.A10265.claim_21 ↔ Audit.A10265s21.claim_1 := by
  constructor
  · intro first p n m k x y s t _ _ _ _ _ _ ht
    constructor
    · intro i _ hi
      rw [nhdsWithin_Ioo_eq_nhdsGT (half_pos hi)]
      exact (first t (s i) ht hi).1
    · intro i j _ _ hj h
      obtain ⟨lj,earlier,_⟩ := first t (s j) ht hj
      have li := (first t (s i) ht (hj.trans h)).1
      constructor
      · obtain ⟨d,hd,hd'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (earlier _ h)
        refine ⟨min d (s j / 2),lt_min hd (half_pos hj),min_le_right _ _,?_⟩
        intro e he hε
        exact hd' ⟨he,lt_of_lt_of_le hε (min_le_left _ _)⟩
      · rw [nhdsWithin_Ioo_eq_nhdsGT (half_pos hj)]
        exact time_ratio ht hj h li lj
  · intro g t s ht hs
    have l := (probe g t s (s+1) ht hs (by linarith)).1
    exact ⟨l,fun r hr => (probe g t s r ht hs hr).2,cutoff_bound hs ht l⟩

end Sub.S10265s21
