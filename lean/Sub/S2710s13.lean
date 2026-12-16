import Mathlib
import Audit.A2710
import Audit.A2710s13

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2710s13

theorem solution : Audit.A2710.claim_13 ↔ Audit.A2710s13.claim_1 := by
  constructor
  · intro h13
    obtain ⟨⟨z0, hz0, hz0eq⟩, hbound⟩ :=
      (h13 2 ⟨fun _ => (1 : ℝ), fun _ => (1 : ℝ), fun _ _ => (0 : ℝ), 2, le_refl 2,
        fun _ => one_pos, fun _ => one_pos, fun _ _ => le_refl 0, by norm_num⟩ 0 0).1
    have hterm : ∀ i : Fin 2,
        0 ≤ z0 i * Real.log (z0 i / (1 : ℝ)) - z0 i + 1 := by
      intro i
      by_cases hx : z0 i = 0
      · simp [hx]
      · have hxpos : 0 < z0 i := lt_of_le_of_ne (hz0 i) (fun h => hx h.symm)
        have hlog := Real.log_le_sub_one_of_pos (show 0 < (z0 i)⁻¹ by positivity)
        rw [Real.log_inv] at hlog
        have hmul := mul_le_mul_of_nonneg_left hlog (le_of_lt hxpos)
        have hinv : z0 i * (z0 i)⁻¹ = 1 := mul_inv_cancel₀ (ne_of_gt hxpos)
        have hexpand : z0 i * ((z0 i)⁻¹ - 1) = 1 - z0 i := by
          rw [mul_sub, hinv, mul_one]
        rw [div_one]
        linarith
    have hUK : 0 ≤ Audit.A2710.UK z0 (fun _ : Fin 2 => (1 : ℝ)) := by
      unfold Audit.A2710.UK Audit.A2710.Ukl
      apply Finset.sum_nonneg
      intro i _
      simpa using hterm i
    have hobjle : Audit.A2710.Uobj 2 (fun _ : Fin 2 => (1 : ℝ))
        (fun _ : Fin 2 => (0 : ℝ)) z0 ≤ 0 := by
      simp only [Audit.A2710.Uobj, Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_sub]
      linarith
    have hs : (2 : ℝ) * Audit.A2710.UdualSum 2 (fun _ : Fin 2 => (1 : ℝ))
        (fun _ : Fin 2 => (0 : ℝ)) - ∑ i : Fin 2, (fun _ : Fin 2 => (1 : ℝ)) i = 2 := by
      norm_num [Audit.A2710.UdualSum, Finset.sum_const, Finset.card_univ]
    have hz0eq' : Audit.A2710.Uobj 2 (fun _ : Fin 2 => (1 : ℝ))
        (fun _ : Fin 2 => (0 : ℝ)) z0 =
        (2 : ℝ) * Audit.A2710.UdualSum 2 (fun _ : Fin 2 => (1 : ℝ))
          (fun _ : Fin 2 => (0 : ℝ)) - ∑ i : Fin 2, (fun _ : Fin 2 => (1 : ℝ)) i := hz0eq
    have hfalse : (2 : ℝ) ≤ 0 := by
      rw [hz0eq', hs] at hobjle
      exact hobjle
    intro n hn a b ha hb τ hτ
    constructor
    · intro u
      refine ⟨⟨⟨fun i => a i * Real.exp (u i / τ), ?_⟩, ?_⟩, ?_⟩
      · simp only [Audit.A2710s13.FstarClosed, Audit.A2710s13.KL]
        linarith
      · intro y hy
        obtain ⟨z, rfl⟩ := hy
        linarith
      · simp only [Audit.A2710s13.Fstar, Audit.A2710s13.FstarClosed]
        linarith
    · intro v
      refine ⟨⟨⟨fun i => b i * Real.exp (v i / τ), ?_⟩, ?_⟩, ?_⟩
      · simp only [Audit.A2710s13.GstarClosed, Audit.A2710s13.KL]
        linarith
      · intro y hy
        obtain ⟨z, rfl⟩ := hy
        linarith
      · simp only [Audit.A2710s13.Gstar, Audit.A2710s13.GstarClosed]
        linarith
  · intro h1
    have hspec := h1 2 (le_refl 2) (fun _ : Fin 2 => (1 : ℝ)) (fun _ : Fin 2 => (1 : ℝ))
      (fun _ => one_pos) (fun _ => one_pos) 2 (by norm_num)
    have hg := (hspec.1 (fun _ : Fin 2 => (0 : ℝ))).1
    have hle := hg.2 (Set.mem_range_self
      (fun i : Fin 2 => if i = 0 then -Real.exp 3 else 0))
    have hexpbound : (3 : ℝ) + 1 ≤ Real.exp 3 := Real.add_one_le_exp 3
    have hfalse : (2 : ℝ) ≤ 0 := by
      simp only [Audit.A2710s13.FstarClosed, Audit.A2710s13.KL, Fin.sum_univ_two,
        Pi.zero_apply, zero_mul, Finset.sum_const_zero, zero_sub, Real.log_neg_eq_log,
        Real.log_exp, div_one, Real.log_one, mul_zero, zero_add] at hle
      norm_num at hle
      linarith
    intro m P u v
    constructor
    · refine ⟨⟨fun _ : Fin m => (0 : ℝ), fun _ => le_refl 0, ?_⟩, ?_⟩
      · simp only [Audit.A2710.Uobj, Audit.A2710.UK, Audit.A2710.Ukl,
          Audit.A2710.UdualSum]
        linarith
      · intro z hz
        simp only [Audit.A2710.Uobj, Audit.A2710.UK, Audit.A2710.Ukl,
          Audit.A2710.UdualSum]
        linarith
    · refine ⟨⟨fun _ : Fin m => (0 : ℝ), fun _ => le_refl 0, ?_⟩, ?_⟩
      · simp only [Audit.A2710.Uobj, Audit.A2710.UK, Audit.A2710.Ukl,
          Audit.A2710.UdualSum]
        linarith
      · intro z hz
        simp only [Audit.A2710.Uobj, Audit.A2710.UK, Audit.A2710.Ukl,
          Audit.A2710.UdualSum]
        linarith

end Sub.S2710s13
