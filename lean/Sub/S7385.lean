import Mathlib
import Audit.A3659

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S7385

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal

private lemma hasDerivAt_exp_half_sq (t : ℝ) :
    HasDerivAt (fun t : ℝ => Real.exp (t ^ 2 / 2)) (t * Real.exp (t ^ 2 / 2)) t := by
  have h1 : HasDerivAt (fun t : ℝ => t ^ 2 / 2) t t := by
    have h2 : HasDerivAt (fun t : ℝ => t ^ 2) (2 * t) t := by
      simpa using hasDerivAt_pow 2 t
    simpa using h2.div_const 2
  have h3 := h1.exp
  simpa [mul_comm] using h3

private lemma deriv_exp_half_sq :
    deriv (fun t : ℝ => Real.exp (t ^ 2 / 2)) = fun t => t * Real.exp (t ^ 2 / 2) := by
  funext t
  exact (hasDerivAt_exp_half_sq t).deriv

private lemma iteratedDeriv_one_exp_half_sq :
    iteratedDeriv 1 (fun t : ℝ => Real.exp (t ^ 2 / 2)) 0 = 0 := by
  rw [iteratedDeriv_one, deriv_exp_half_sq]
  simp

private lemma deriv_two_exp_half_sq :
    deriv (fun t : ℝ => t * Real.exp (t ^ 2 / 2)) =
      fun t => (1 + t ^ 2) * Real.exp (t ^ 2 / 2) := by
  funext t
  have h := (hasDerivAt_id t).mul (hasDerivAt_exp_half_sq t)
  have hfun : (id * fun t : ℝ => Real.exp (t ^ 2 / 2)) =
      fun t => t * Real.exp (t ^ 2 / 2) := by
    funext x
    simp
  have hval : 1 * Real.exp (t ^ 2 / 2) + id t * (t * Real.exp (t ^ 2 / 2)) =
      (1 + t ^ 2) * Real.exp (t ^ 2 / 2) := by
    simp
    ring
  rw [hfun, hval] at h
  exact h.deriv

private lemma iteratedDeriv_two_exp_half_sq :
    iteratedDeriv 2 (fun t : ℝ => Real.exp (t ^ 2 / 2)) 0 = 1 := by
  have h2 : iteratedDeriv 2 (fun t : ℝ => Real.exp (t ^ 2 / 2)) =
      deriv (fun t : ℝ => t * Real.exp (t ^ 2 / 2)) := by
    rw [show (2:ℕ) = 1 + 1 by norm_num, iteratedDeriv_succ, iteratedDeriv_one, deriv_exp_half_sq]
  rw [h2, deriv_two_exp_half_sq]
  norm_num

private lemma deriv_three_exp_half_sq :
    deriv (fun t : ℝ => (1 + t ^ 2) * Real.exp (t ^ 2 / 2)) =
      fun t => (3 * t + t ^ 3) * Real.exp (t ^ 2 / 2) := by
  funext t
  have h3 : HasDerivAt (fun t : ℝ => t ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
  have h4 := (hasDerivAt_const (x := t) (c := (1:ℝ))).add h3
  have hfun : ((fun _ : ℝ => (1:ℝ)) + fun t : ℝ => t ^ 2) = fun t => 1 + t ^ 2 := by
    funext x
    simp
  have hval : 0 + 2 * t = 2 * t := by ring
  rw [hfun, hval] at h4
  have h := h4.mul (hasDerivAt_exp_half_sq t)
  have hfun2 : ((fun t : ℝ => 1 + t ^ 2) * fun t : ℝ => Real.exp (t ^ 2 / 2)) =
      fun t => (1 + t ^ 2) * Real.exp (t ^ 2 / 2) := by
    funext x
    simp
  have hval2 : 2 * t * Real.exp (t ^ 2 / 2) + (1 + t ^ 2) * (t * Real.exp (t ^ 2 / 2)) =
      (3 * t + t ^ 3) * Real.exp (t ^ 2 / 2) := by
    ring
  rw [hfun2, hval2] at h
  exact h.deriv

private lemma deriv_four_exp_half_sq :
    deriv (fun t : ℝ => (3 * t + t ^ 3) * Real.exp (t ^ 2 / 2)) =
      fun t => (3 + 6 * t ^ 2 + t ^ 4) * Real.exp (t ^ 2 / 2) := by
  funext t
  have h3 : HasDerivAt (fun t : ℝ => 3 * t) 3 t := by simpa using (hasDerivAt_id t).const_mul 3
  have h4 : HasDerivAt (fun t : ℝ => t ^ 3) (3 * t ^ 2) t := by simpa using hasDerivAt_pow 3 t
  have h5 := h3.add h4
  have hfun : ((fun t : ℝ => 3 * t) + fun t : ℝ => t ^ 3) = fun t => 3 * t + t ^ 3 := by
    funext x
    simp
  have hval : 3 + 3 * t ^ 2 = 3 + 3 * t ^ 2 := rfl
  rw [hfun, hval] at h5
  have h := h5.mul (hasDerivAt_exp_half_sq t)
  have hfun2 : ((fun t : ℝ => 3 * t + t ^ 3) * fun t : ℝ => Real.exp (t ^ 2 / 2)) =
      fun t => (3 * t + t ^ 3) * Real.exp (t ^ 2 / 2) := by
    funext x
    simp
  have hval2 : (3 + 3 * t ^ 2) * Real.exp (t ^ 2 / 2) + (3 * t + t ^ 3) * (t * Real.exp (t ^ 2 / 2)) =
      (3 + 6 * t ^ 2 + t ^ 4) * Real.exp (t ^ 2 / 2) := by
    ring
  rw [hfun2, hval2] at h
  exact h.deriv

private lemma iteratedDeriv_four_exp_half_sq :
    iteratedDeriv 4 (fun t : ℝ => Real.exp (t ^ 2 / 2)) 0 = 3 := by
  have h2 : iteratedDeriv 2 (fun t : ℝ => Real.exp (t ^ 2 / 2)) =
      deriv (fun t : ℝ => t * Real.exp (t ^ 2 / 2)) := by
    rw [show (2:ℕ) = 1 + 1 by norm_num, iteratedDeriv_succ, iteratedDeriv_one, deriv_exp_half_sq]
  have h3 : iteratedDeriv 3 (fun t : ℝ => Real.exp (t ^ 2 / 2)) =
      deriv (fun t : ℝ => (1 + t ^ 2) * Real.exp (t ^ 2 / 2)) := by
    rw [show (3:ℕ) = 2 + 1 by norm_num, iteratedDeriv_succ, h2, deriv_two_exp_half_sq]
  have h4 : iteratedDeriv 4 (fun t : ℝ => Real.exp (t ^ 2 / 2)) =
      deriv (fun t : ℝ => (3 * t + t ^ 3) * Real.exp (t ^ 2 / 2)) := by
    rw [show (4:ℕ) = 3 + 1 by norm_num, iteratedDeriv_succ, h3, deriv_three_exp_half_sq]
  rw [h4, deriv_four_exp_half_sq]
  norm_num

theorem solution : Audit.A3659.claim_35 := by
  intro n hn ν hν σ hσ
  dsimp only
  haveI : IsProbabilityMeasure ν := hν.1
  have hmgf : mgf id ν = fun t : ℝ => Real.exp (t ^ 2 / 2) := by
    funext t
    have h := (hν.2 t).2
    simpa [mgf, mul_one] using h
  have h0mem : 0 ∈ interior (integrableExpSet id ν) := by
    have h_univ : integrableExpSet id ν = Set.univ :=
      Set.eq_univ_of_forall (fun t => (hν.2 t).1)
    rw [h_univ]
    simp
  have hmom : ∀ k : ℕ, ∫ x : ℝ, x ^ k ∂ν =
      iteratedDeriv k (fun t : ℝ => Real.exp (t ^ 2 / 2)) 0 := by
    intro k
    have h := iteratedDeriv_mgf_zero (X := id) (μ := ν) h0mem k
    rw [hmgf] at h
    simpa using h.symm
  have hm1 : ∫ x : ℝ, x ∂ν = 0 := by
    have h := hmom 1
    rw [iteratedDeriv_one_exp_half_sq] at h
    simpa using h
  have hm2 : ∫ x : ℝ, x ^ 2 ∂ν = 1 := by
    have h := hmom 2
    rw [iteratedDeriv_two_exp_half_sq] at h
    simpa using h
  have hm4 : ∫ x : ℝ, x ^ 4 ∂ν = 3 := by
    have h := hmom 4
    rw [iteratedDeriv_four_exp_half_sq] at h
    simpa using h
  have hint2 : Integrable (fun x : ℝ => x ^ 2) ν :=
    integrable_pow_of_mem_interior_integrableExpSet h0mem 2
  have hint4 : Integrable (fun x : ℝ => x ^ 4) ν :=
    integrable_pow_of_mem_interior_integrableExpSet h0mem 4
  have hXmem : MemLp (fun y : ℝ => y ^ 2) 2 ν := by
    rw [memLp_two_iff_integrable_sq (by fun_prop)]
    have h : (fun y : ℝ => (y ^ 2) ^ 2) = fun y => y ^ 4 := by
      funext y
      ring
    rwa [h]
  have hvar_one : variance (fun y : ℝ => y ^ 2) ν = 2 := by
    rw [variance_eq_sub hXmem]
    have hsq : (∫ y : ℝ, (y ^ 2) ^ 2 ∂ν) = 3 := by
      have h : (fun y : ℝ => (y ^ 2) ^ 2) = fun y => y ^ 4 := by
        funext y
        ring
      rw [h, hm4]
    change (∫ y : ℝ, (y ^ 2) ^ 2 ∂ν) - (∫ y : ℝ, y ^ 2 ∂ν) ^ 2 = 2
    rw [hsq, hm2]
    norm_num
  have hZmem : MemLp (fun x : Fin n → ℝ => ∑ i, (x i) ^ 2) 2 (Measure.pi (fun _ : Fin n => ν)) := by
    have h : MemLp (fun x : Fin n → ℝ => ∑ i ∈ (Finset.univ : Finset (Fin n)), (x i) ^ 2) 2
        (Measure.pi (fun _ : Fin n => ν)) := by
      apply memLp_finsetSum
      intro i _
      exact hXmem.comp_measurePreserving (measurePreserving_eval _ i)
    simpa using h
  have hZmean : ∫ x : Fin n → ℝ, (∑ i, (x i) ^ 2) ∂(Measure.pi (fun _ : Fin n => ν)) = (n : ℝ) := by
    rw [integral_finsetSum]
    · simp_rw [integral_comp_eval (X := fun _ : Fin n => ℝ) (μ := fun _ : Fin n => ν)
        (f := fun y : ℝ => y ^ 2) (by fun_prop)]
      simp [hm2]
    · intro i _
      exact integrable_comp_eval (X := fun _ : Fin n => ℝ) (μ := fun _ : Fin n => ν)
        (f := fun y : ℝ => y ^ 2) hint2
  have hvarZ : variance (fun x : Fin n → ℝ => ∑ i, (x i) ^ 2)
      (Measure.pi (fun _ : Fin n => ν)) = 2 * (n : ℝ) := by
    have h := variance_sum_pi (μ := fun _ : Fin n => ν)
      (X := fun _ => fun y : ℝ => y ^ 2) (fun _ => hXmem)
    have h2 : (∑ i : Fin n, fun ω : Fin n → ℝ => (fun y : ℝ => y ^ 2) (ω i)) =
        fun x : Fin n → ℝ => ∑ i, (x i) ^ 2 := by
      funext x
      simp
    rw [h2] at h
    simp only [hvar_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at h
    rw [h]
    ring
  have hintVar : ∫ x : Fin n → ℝ, (∑ i, (x i) ^ 2 - (n : ℝ)) ^ 2
      ∂(Measure.pi (fun _ : Fin n => ν)) = 2 * (n : ℝ) := by
    have h := variance_eq_integral (μ := Measure.pi (fun _ : Fin n => ν))
      (X := fun x : Fin n → ℝ => ∑ i, (x i) ^ 2) hZmem.aemeasurable
    rw [hvarZ, hZmean] at h
    exact h.symm
  have hYeq : ∀ x : Fin n → ℝ,
      Audit.A3659.srGaussianSquares35 n σ x = σ ^ 2 * ∑ i, (x i) ^ 2 := by
    intro x
    unfold Audit.A3659.srGaussianSquares35
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  have hYmean : ∫ x : Fin n → ℝ, Audit.A3659.srGaussianSquares35 n σ x
      ∂(Measure.pi (fun _ : Fin n => ν)) = σ ^ 2 * (n : ℝ) := by
    simp_rw [hYeq]
    rw [integral_const_mul, hZmean]
  have hYmem : MemLp (Audit.A3659.srGaussianSquares35 n σ) 2
      (Measure.pi (fun _ : Fin n => ν)) := by
    have h : (Audit.A3659.srGaussianSquares35 n σ) =
        fun x : Fin n → ℝ => σ ^ 2 * ∑ i, (x i) ^ 2 := by
      funext x
      exact hYeq x
    rw [h]
    exact hZmem.const_mul _
  have hsecond : ∫ x : Fin n → ℝ,
      (Audit.A3659.srGaussianSquares35 n σ x - σ ^ 2 * (n : ℝ)) ^ 2
      ∂(Measure.pi (fun _ : Fin n => ν)) = σ ^ 4 * (2 * (n : ℝ)) := by
    have hsub : ∀ x : Fin n → ℝ,
        Audit.A3659.srGaussianSquares35 n σ x - σ ^ 2 * (n : ℝ) =
          σ ^ 2 * (∑ i, (x i) ^ 2 - (n : ℝ)) := by
      intro x
      rw [hYeq x]
      ring
    simp_rw [hsub]
    have hcongr : ∀ x : Fin n → ℝ,
        (σ ^ 2 * (∑ i, (x i) ^ 2 - (n : ℝ))) ^ 2 =
          σ ^ 4 * ((∑ i, (x i) ^ 2 - (n : ℝ)) ^ 2) := by
      intro x
      ring
    simp_rw [hcongr]
    rw [integral_const_mul, hintVar]
  have hsqrt : Real.sqrt (∫ x : Fin n → ℝ,
      (Audit.A3659.srGaussianSquares35 n σ x - σ ^ 2 * (n : ℝ)) ^ 2
      ∂(Measure.pi (fun _ : Fin n => ν))) = σ ^ 2 * Real.sqrt (2 * (n : ℝ)) := by
    rw [hsecond]
    rw [show σ ^ 4 * (2 * (n : ℝ)) = (σ ^ 2) ^ 2 * (2 * (n : ℝ)) by ring]
    rw [Real.sqrt_mul (by positivity : (0:ℝ) ≤ (σ ^ 2) ^ 2)]
    rw [Real.sqrt_sq (by positivity : (0:ℝ) ≤ σ ^ 2)]
  have htail : ∀ lam : ℝ, 2 ≤ lam →
      (Measure.pi (fun _ : Fin n => ν))
        {x | σ ^ 2 * (n : ℝ) + lam * (σ ^ 2 * Real.sqrt (2 * (n : ℝ))) <
          Audit.A3659.srGaussianSquares35 n σ x} ≤ ENNReal.ofReal (1 / lam ^ 2) := by
    intro lam hlam
    have h2n : (0:ℝ) < 2 * (n : ℝ) := by
      have : (0:ℝ) < (n : ℝ) := Nat.cast_pos.2 hn
      linarith
    have hs : 0 < σ ^ 2 * Real.sqrt (2 * (n : ℝ)) := by positivity
    have hc' : 0 < lam * (σ ^ 2 * Real.sqrt (2 * (n : ℝ))) := by
      have : 0 < lam := by linarith
      exact mul_pos this hs
    have hYvar : variance (Audit.A3659.srGaussianSquares35 n σ)
        (Measure.pi (fun _ : Fin n => ν)) = σ ^ 4 * (2 * (n : ℝ)) := by
      rw [variance_eq_integral hYmem.aemeasurable, hYmean]
      exact hsecond
    have hratio : variance (Audit.A3659.srGaussianSquares35 n σ)
        (Measure.pi (fun _ : Fin n => ν)) / (lam * (σ ^ 2 * Real.sqrt (2 * (n : ℝ)))) ^ 2
        = 1 / lam ^ 2 := by
      rw [hYvar]
      have hden : (lam * (σ ^ 2 * Real.sqrt (2 * (n : ℝ)))) ^ 2 =
          lam ^ 2 * (σ ^ 4 * (2 * (n : ℝ))) := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity : (0:ℝ) ≤ 2 * (n : ℝ))]
        ring
      rw [hden]
      have hA : (σ ^ 4 * (2 * (n : ℝ))) ≠ 0 := by
        have : 0 < σ ^ 4 * (2 * (n : ℝ)) := by positivity
        exact this.ne'
      have hL : lam ^ 2 ≠ 0 := pow_ne_zero 2 (by linarith)
      field_simp
    have hcheb := meas_ge_le_variance_div_sq
      (μ := Measure.pi (fun _ : Fin n => ν)) hYmem hc'
    have hsub : {x : Fin n → ℝ |
        σ ^ 2 * (n : ℝ) + lam * (σ ^ 2 * Real.sqrt (2 * (n : ℝ))) <
          Audit.A3659.srGaussianSquares35 n σ x} ⊆
        {x : Fin n → ℝ | lam * (σ ^ 2 * Real.sqrt (2 * (n : ℝ))) ≤
          |Audit.A3659.srGaussianSquares35 n σ x -
            (Measure.pi (fun _ : Fin n => ν))[Audit.A3659.srGaussianSquares35 n σ]|} := by
      intro x hx
      simp only [Set.mem_setOf_eq] at hx ⊢
      rw [hYmean]
      have h1 : lam * (σ ^ 2 * Real.sqrt (2 * (n : ℝ))) <
          Audit.A3659.srGaussianSquares35 n σ x - σ ^ 2 * (n : ℝ) := by linarith
      have h2 : 0 ≤ Audit.A3659.srGaussianSquares35 n σ x - σ ^ 2 * (n : ℝ) := by linarith
      calc lam * (σ ^ 2 * Real.sqrt (2 * (n : ℝ)))
          ≤ Audit.A3659.srGaussianSquares35 n σ x - σ ^ 2 * (n : ℝ) := h1.le
        _ = |Audit.A3659.srGaussianSquares35 n σ x - σ ^ 2 * (n : ℝ)| := (abs_of_nonneg h2).symm
    calc (Measure.pi (fun _ : Fin n => ν))
          {x | σ ^ 2 * (n : ℝ) + lam * (σ ^ 2 * Real.sqrt (2 * (n : ℝ))) <
            Audit.A3659.srGaussianSquares35 n σ x}
        ≤ (Measure.pi (fun _ : Fin n => ν))
          {x | lam * (σ ^ 2 * Real.sqrt (2 * (n : ℝ))) ≤
            |Audit.A3659.srGaussianSquares35 n σ x -
              (Measure.pi (fun _ : Fin n => ν))[Audit.A3659.srGaussianSquares35 n σ]|} := measure_mono hsub
      _ ≤ ENNReal.ofReal (variance (Audit.A3659.srGaussianSquares35 n σ)
            (Measure.pi (fun _ : Fin n => ν)) /
            (lam * (σ ^ 2 * Real.sqrt (2 * (n : ℝ)))) ^ 2) := hcheb
      _ = ENNReal.ofReal (1 / lam ^ 2) := by rw [hratio]
  have hmap : Measure.map (Audit.A3659.srGaussianSquares35 n σ)
      (Measure.pi (fun _ : Fin n => ν)) =
      Measure.map (fun z : ℝ => σ ^ 2 * z) (Audit.A3659.srChiSquare35 n ν) := by
    unfold Audit.A3659.srChiSquare35
    have hY : (Audit.A3659.srGaussianSquares35 n σ) =
        (fun z : ℝ => σ ^ 2 * z) ∘ (Audit.A3659.srGaussianSquares35 n 1) := by
      funext x
      rw [Function.comp_apply, hYeq x]
      have h1 : Audit.A3659.srGaussianSquares35 n 1 x = ∑ i, (x i) ^ 2 := by
        unfold Audit.A3659.srGaussianSquares35
        simp
      rw [h1]
    rw [hY, Measure.map_map (by fun_prop)]
    unfold Audit.A3659.srGaussianSquares35
    fun_prop
  exact ⟨hmap, hYmean, hsqrt, htail⟩

end Sub.S7385
