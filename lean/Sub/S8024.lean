import Audit.A7056

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8024

open Filter Topology MeasureTheory
open scoped Interval
open Audit.A7056 (H Hf)

theorem H_one_eq (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1) :
    H [1] x = - Real.log (1 - x) := by
  have hH : H [1] x = ∫ y in (0 : ℝ)..x, (1 : ℝ) / (1 - y) := by
    simp [H, Hf]
  rw [hH]
  have hyx : ∀ y ∈ Set.uIcc (0 : ℝ) x, y ≤ x := by
    intro y hy
    rcases Set.mem_uIcc.mp hy with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact h2
    · linarith
  have hne : ∀ y ∈ Set.uIcc (0 : ℝ) x, (1 : ℝ) - y ≠ 0 := by
    intro y hy
    have := hyx y hy
    linarith
  have hderiv : ∀ y ∈ Set.uIcc (0 : ℝ) x, HasDerivAt (fun y : ℝ => -Real.log (1 - y)) (1 / (1 - y)) y := by
    intro y hy
    have hy1 : (1 : ℝ) - y ≠ 0 := hne y hy
    have h1 : HasDerivAt (fun y : ℝ => 1 - y) (-1) y := by
      simpa using (hasDerivAt_id y).const_sub 1
    have h2 : HasDerivAt (fun y : ℝ => Real.log (1 - y)) ((-1) / (1 - y)) y := HasDerivAt.log h1 hy1
    have h3 : HasDerivAt (fun y : ℝ => -Real.log (1 - y)) (-((-1) / (1 - y))) y := h2.neg
    convert h3 using 1
    field_simp
  have hint : IntervalIntegrable (fun y : ℝ => (1 : ℝ) / (1 - y)) volume 0 x := by
    have hc : ContinuousOn (fun y : ℝ => (1 : ℝ) / (1 - y)) (Set.uIcc 0 x) :=
      continuousOn_const.div (continuousOn_const.sub continuousOn_id) hne
    exact hc.intervalIntegrable
  have hmain := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  simpa using hmain

theorem tendsto_H_one_atTop_left :
    Tendsto (fun x : ℝ => H [1] x) (𝓝[<] (1 : ℝ)) atTop := by
  have hbase : Tendsto (fun x : ℝ => -Real.log (1 - x)) (𝓝[<] (1 : ℝ)) atTop := by
    rw [Filter.tendsto_atTop]
    intro M
    have hU : Set.Ioi (1 - Real.exp (-M)) ∈ 𝓝[<] (1 : ℝ) :=
      nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds (by rw [Set.mem_Ioi]; linarith [Real.exp_pos (-M)]))
    have hI1 : Set.Iio (1 : ℝ) ∈ 𝓝[<] (1 : ℝ) := self_mem_nhdsWithin
    have hI0 : Set.Ioi (0 : ℝ) ∈ 𝓝[<] (1 : ℝ) :=
      nhdsWithin_le_nhds ((isOpen_Ioi (a := (0 : ℝ))).mem_nhds (by rw [Set.mem_Ioi]; norm_num))
    filter_upwards [hU, hI1, hI0] with x hx hx1 hx0
    have hx' : 1 - Real.exp (-M) < x := hx
    have hx1' : x < 1 := hx1
    have hx0' : 0 < x := hx0
    have hpos : 0 < 1 - x := by linarith
    have hlt : 1 - x < Real.exp (-M) := by linarith
    have hlog := (Real.log_lt_iff_lt_exp hpos).mpr hlt
    linarith
  refine hbase.congr' ?_
  filter_upwards [self_mem_nhdsWithin (s := Set.Iio (1 : ℝ)),
    nhdsWithin_le_nhds ((isOpen_Ioi (a := (0 : ℝ))).mem_nhds (by rw [Set.mem_Ioi]; norm_num))] with x hx1 hx0
  exact (H_one_eq x hx0 hx1).symm

theorem nhdsLT_one_le_nhdsWithin_Ioc :
    𝓝[<] (1 : ℝ) ≤ 𝓝[Set.Ioc 0 1] 1 := by
  intro A hA
  rw [mem_nhdsWithin] at hA ⊢
  obtain ⟨u, hu, h1u, hsu⟩ := hA
  refine ⟨u ∩ Set.Ioi (0 : ℝ), hu.inter isOpen_Ioi, ⟨h1u, by norm_num⟩, ?_⟩
  intro x hx
  exact hsu ⟨hx.1.1, hx.1.2, le_of_lt hx.2⟩

theorem refute_claim_12 : ¬ Audit.A7056.claim_12 := by
  intro h
  have h12 := h [1] 1 ?_ ?_
  · have hAt : AnalyticWithinAt ℝ (fun x : ℝ => H [1] x) (Set.Ioc 0 1) 1 :=
      h12.1 1 (by norm_num)
    have hcont : Tendsto (fun x : ℝ => H [1] x) (𝓝[Set.Ioc 0 1] 1) (𝓝 (H [1] 1)) :=
      hAt.continuousWithinAt
    exact not_tendsto_atTop_of_tendsto_nhds (hcont.mono_left nhdsLT_one_le_nhdsWithin_Ioc)
      tendsto_H_one_atTop_left
  · intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    subst ha
    norm_num [Set.mem_Ioo]
  · norm_num

theorem nhdsWithin_ne_one_le : 𝓝[<] (1 : ℝ) ≤ 𝓝[≠] (1 : ℝ) := by
  intro A hA
  rw [mem_nhdsWithin] at hA ⊢
  obtain ⟨u, hu, h1u, hsu⟩ := hA
  exact ⟨u, hu, h1u, fun x hx => hsu ⟨hx.1, ne_of_lt hx.2⟩⟩

theorem tendsto_H_one_div_sub :
    Tendsto (fun x : ℝ => H [1] (1 - x) / (1 - x)) (𝓝[<] (1 : ℝ)) (𝓝 1) := by
  have hbase : Tendsto (slope Real.log 1) (𝓝[<] (1 : ℝ)) (𝓝 1) := by
    have h := (Real.hasDerivAt_log (by norm_num : (1 : ℝ) ≠ 0)).tendsto_slope
    simpa using h.mono_left nhdsWithin_ne_one_le
  refine hbase.congr' ?_
  filter_upwards [self_mem_nhdsWithin (s := Set.Iio (1 : ℝ)),
    nhdsWithin_le_nhds ((isOpen_Ioi (a := (0 : ℝ))).mem_nhds (by rw [Set.mem_Ioi]; norm_num))] with x hx1 hx0
  have hx0' : 0 < x := hx0
  have hx1' : x < 1 := hx1
  have hHx : H [1] (1 - x) = -Real.log x := by
    have h := H_one_eq (1 - x) (by linarith) (by linarith)
    simpa using h
  rw [hHx, slope_def_field]
  have hlog1 : Real.log 1 = 0 := Real.log_one
  rw [hlog1]
  have hxne : x - 1 ≠ 0 := by linarith
  have hxne2 : 1 - x ≠ 0 := by linarith
  field_simp
  ring

theorem refute_claim_13 : ¬ Audit.A7056.claim_13 := by
  intro h
  have h13 := h [1] 1 ?_ ?_ ?_
  · have hAt : AnalyticWithinAt ℝ (fun x : ℝ => H [1] (1 - x) / (1 - x)) (Set.Ioc 0 1) 1 :=
      h13.2 1 (by norm_num)
    have hcont : Tendsto (fun x : ℝ => H [1] (1 - x) / (1 - x)) (𝓝[Set.Ioc 0 1] 1)
        (𝓝 (H [1] (1 - 1) / (1 - 1))) := hAt.continuousWithinAt
    have hH0 : H [1] (1 - 1) / (1 - 1) = 0 := by
      have h0 : H [1] (0 : ℝ) = 0 := by simp [H]
      rw [show (1 : ℝ) - 1 = 0 by norm_num]
      rw [h0]
      norm_num
    have hlow : Tendsto (fun x : ℝ => H [1] (1 - x) / (1 - x)) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
      rw [← hH0]
      exact hcont.mono_left nhdsLT_one_le_nhdsWithin_Ioc
    have hup := tendsto_H_one_div_sub
    exact zero_ne_one (tendsto_nhds_unique hlow hup)
  · intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    subst ha
    norm_num [Set.mem_Ioo]
  · simp
  · norm_num

end Sub.S8024
