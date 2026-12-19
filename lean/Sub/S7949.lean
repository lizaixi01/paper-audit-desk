import Mathlib
import Audit.A4480

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S7949

open Real Filter Topology

-- Two strict tangent/trapezoid estimates for the logarithm.
theorem logWindow {x : ℝ} (hx : 1 < x) :
    2*(x-1)/(x+1) < log x ∧ log x < (x-1/x)/2 := by
  let f := fun z : ℝ => log z - 2*(z-1)/(z+1)
  let g := fun z : ℝ => (z-1/z)/2 - log z
  have df (z : ℝ) (hz : 1 ≤ z) :
      HasDerivAt f ((z-1)^2/(z*(z+1)^2)) z := by
    have pos : 0<z := by linarith
    have t := (hasDerivAt_log pos.ne').sub
      (((((hasDerivAt_id' z).sub_const 1).const_mul 2).div
        ((hasDerivAt_id' z).add_const 1)) (by dsimp;positivity))
    convert t using 1
    field_simp
    ring
  have dg (z : ℝ) (hz : 1 ≤ z) :
      HasDerivAt g ((z-1)^2/(2*z^2)) z := by
    have pos : 0<z := by linarith
    have t := (((hasDerivAt_id' z).sub
      ((hasDerivAt_const z (1:ℝ)).div (hasDerivAt_id' z) pos.ne')).div_const 2).sub
        (hasDerivAt_log pos.ne')
    convert t using 1
    field_simp
    ring
  have fst : StrictMonoOn f (Set.Ici 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici _)
      (fun z hz => (df z hz).continuousAt.continuousWithinAt) ?_
    intro z hz
    rw [interior_Ici] at hz
    have h : 1 < z := hz
    rw [(df z h.le).deriv]
    have p : 0<z := by linarith
    exact div_pos (sq_pos_of_pos (by linarith)) (by positivity)
  have snd : StrictMonoOn g (Set.Ici 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici _)
      (fun z hz => (dg z hz).continuousAt.continuousWithinAt) ?_
    intro z hz
    rw [interior_Ici] at hz
    have h : 1 < z := hz
    rw [(dg z h.le).deriv]
    have p : 0<z := by linarith
    exact div_pos (sq_pos_of_pos (by linarith)) (by positivity)
  have h1 := fst (show 1 ∈ Set.Ici (1:ℝ) by simp) hx.le hx
  have h2 := snd (show 1 ∈ Set.Ici (1:ℝ) by simp) hx.le hx
  rw [show f 1=0 by simp [f]] at h1
  rw [show g 1=0 by simp [g]] at h2
  exact ⟨sub_pos.mp h1,sub_pos.mp h2⟩

noncomputable def lo (x : ℝ) := 1/(2*x)
noncomputable def hi (x : ℝ) := 1/x - lo (x+1)

theorem increment {x : ℝ} (pos : 0<x) :
    lo x-lo (x+1) < 1/x-log ((x+1)/x) ∧
    1/x-log ((x+1)/x) < hi x-hi (x+1) := by
  obtain ⟨lower,upper⟩ := logWindow ((one_lt_div pos).mpr (by linarith : x<x+1))
  constructor
  · refine lt_of_eq_of_lt ?_ (sub_lt_sub_left upper (1/x))
    unfold lo
    field_simp
    ring
  · apply lt_trans (sub_lt_sub_left lower (1/x))
    unfold hi lo
    rw [show 2*((x+1)/x-1)/((x+1)/x+1) = 2/(2*x+1) by field_simp;ring]
    field_simp
    nlinarith

noncomputable def lowerSeq (n : ℕ) := eulerMascheroniSeq n + lo (n+1)
noncomputable def upperSeq (n : ℕ) := eulerMascheroniSeq n + hi (n+1)

theorem gapStep (n : ℕ) :
    eulerMascheroniSeq (n+1)-eulerMascheroniSeq n =
      1/((n:ℝ)+1)-log (((n:ℝ)+1+1)/(n+1)) := by
  rw [log_div (by positivity) (by positivity)]
  simp only [eulerMascheroniSeq,harmonic_succ,Rat.cast_add,Rat.cast_inv,Rat.cast_one,
    Rat.cast_natCast,Nat.cast_succ,one_div]
  ring

theorem lowerStrict : StrictMono lowerSeq := by
  apply strictMono_nat_of_lt_succ
  intro n
  have h := (increment (by positivity : 0 < (n:ℝ)+1)).1
  rw [←gapStep] at h
  unfold lowerSeq
  rw [Nat.cast_succ]
  linarith

theorem upperStrict : StrictAnti upperSeq := by
  apply strictAnti_nat_of_succ_lt
  intro n
  have h := (increment (by positivity : 0 < (n:ℝ)+1)).2
  rw [←gapStep] at h
  unfold upperSeq
  rw [Nat.cast_succ]
  linarith

theorem bracket (n : ℕ) :
    lowerSeq n < eulerMascheroniConstant ∧ eulerMascheroniConstant < upperSeq n := by
  have a : Tendsto (fun i : ℕ => (i:ℝ)+1) atTop atTop :=
    tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  have small : Tendsto (fun x : ℝ => lo x) atTop (𝓝 0) := by
    have h := tendsto_inv_atTop_zero (𝕜 := ℝ)
    have e : (fun x : ℝ => lo x) = fun x => (2:ℝ)⁻¹*x⁻¹ := by
      ext x; simp [lo,mul_comm]
    rw [e]
    simpa using h.const_mul (2:ℝ)⁻¹
  have small' : Tendsto (fun x : ℝ => hi x) atTop (𝓝 0) := by
    have h := small.comp (tendsto_atTop_add_const_right atTop (1:ℝ) tendsto_id)
    unfold hi
    simpa [Function.comp_def] using (tendsto_inv_atTop_zero (𝕜 := ℝ)).sub h
  have l : Tendsto lowerSeq atTop (𝓝 eulerMascheroniConstant) := by
    unfold lowerSeq
    simpa [Function.comp_def] using tendsto_eulerMascheroniSeq.add (small.comp a)
  have u : Tendsto upperSeq atTop (𝓝 eulerMascheroniConstant) := by
    unfold upperSeq
    simpa [Function.comp_def] using tendsto_eulerMascheroniSeq.add (small'.comp a)
  exact ⟨(lowerStrict (Nat.lt_succ_self n)).trans_le (lowerStrict.monotone.ge_of_tendsto l _),
    lt_of_le_of_lt (upperStrict.antitone.le_of_tendsto u _) (upperStrict (Nat.lt_succ_self n))⟩

theorem prove_claim_2 : Audit.A4480.claim_2 := by
  intro r hr
  have e : ((r-1:ℕ) : ℝ)+1 = r := by exact_mod_cast Nat.sub_add_cancel hr
  obtain ⟨a,b⟩ := bracket (r-1)
  simp only [lowerSeq,upperSeq,eulerMascheroniSeq,e,hi,lo] at a b
  have pos : 0 < (r:ℝ) := by exact_mod_cast hr
  have eq : 1/(r:ℝ) - 1/(2*(r+1:ℝ)) = (r+2:ℝ)/(2*r*(r+1)) := by
    field_simp
    ring
  rw [eq] at b
  constructor <;> linarith

end Sub.S7949
