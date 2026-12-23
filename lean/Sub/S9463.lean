import Mathlib
import Audit.A9084

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9463

open Audit.A9084

theorem auxCotKey (u : ℂ) (hu : ‖u‖ = 1) (hu1 : u ≠ 1) :
    ((Real.cos (Complex.arg u / 2) / Real.sin (Complex.arg u / 2) : ℝ) : ℂ) *
      (u - 1) = Complex.I * (u + 1) := by
  set θ : ℝ := Complex.arg u with hθdef
  have hu0 : u ≠ 0 := by
    intro h
    rw [h] at hu
    simp at hu
  have hre : u.re = Real.cos θ := by
    have h := Complex.cos_arg hu0
    rw [hu] at h
    simpa [hθdef] using h.symm
  have him : u.im = Real.sin θ := by
    have h := Complex.sin_arg u
    rw [hu] at h
    simpa [hθdef] using h.symm
  have hs : Real.sin (θ / 2) ≠ 0 := by
    intro h0
    apply hu1
    apply Complex.ext
    · have hcos : Real.cos θ = 1 := by
        have h1 : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
          have h2 : θ = θ / 2 + θ / 2 := by ring
          conv_lhs => rw [h2]
          rw [Real.cos_add]
          have h3 := Real.sin_sq_add_cos_sq (θ / 2)
          nlinarith
        rw [h0] at h1
        simpa using h1
      simp [hre, hcos]
    · have hsin : Real.sin θ = 0 := by
        have h2 : θ = θ / 2 + θ / 2 := by ring
        conv_lhs => rw [h2]
        rw [Real.sin_add, h0]
        simp
      simp [him, hsin]
  have hcot : Real.cos (θ / 2) / Real.sin (θ / 2) =
      Real.sin θ / (1 - Real.cos θ) := by
    have hsin : Real.sin θ =
        2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
      have h2 : θ = θ / 2 + θ / 2 := by ring
      conv_lhs => rw [h2]
      rw [Real.sin_add]
      ring
    have hcos : 1 - Real.cos θ = 2 * Real.sin (θ / 2) ^ 2 := by
      have h1 : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
        have h2 : θ = θ / 2 + θ / 2 := by ring
        conv_lhs => rw [h2]
        rw [Real.cos_add]
        have h3 := Real.sin_sq_add_cos_sq (θ / 2)
        nlinarith
      linarith
    rw [hsin, hcos]
    field_simp
  have hden : (1 : ℝ) - Real.cos θ ≠ 0 := by
    intro h0
    have hcos : Real.cos θ = 1 := by linarith
    have hsin : Real.sin θ = 0 := by
      have h3 := Real.sin_sq_add_cos_sq θ
      rw [hcos] at h3
      nlinarith [sq_nonneg (Real.sin θ)]
    apply hu1
    apply Complex.ext <;> simp [hre, him, hcos, hsin]
  rw [hcot]
  have hu_eq : u = (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I := by
    apply Complex.ext
    · simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im]
      rw [hre]
      ring
    · simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im]
      rw [him]
      ring
  rw [hu_eq]
  have hdenC : (1 : ℂ) - (Real.cos θ : ℂ) ≠ 0 := by
    exact_mod_cast hden
  simp only [Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_one]
  rw [div_mul_eq_mul_div, div_eq_iff hdenC]
  have hscC : (Real.sin θ : ℂ) ^ 2 + (Real.cos θ : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.sin_sq_add_cos_sq θ
  linear_combination Complex.I * hscC +
    ((Real.sin θ : ℂ) * (Real.cos θ : ℂ) - (Real.sin θ : ℂ)) *
      Complex.I_mul_I

theorem prove_claim_15 : claim_15 := by
  intro S hS a b c d ha hb hc hd haS hbS hcS hdS
  set pC : ℂ := ((a : ℝ) - d + b) + ((b : ℝ) + c - a) * Complex.I with hpCdef
  set qC : ℂ := ((a : ℝ) + d - b) + ((b : ℝ) - c + a) * Complex.I with hqCdef
  have hgrid : ∀ (z : ℂ) (m n : ℤ), -(2 * (S : ℤ)) ≤ m → m ≤ 2 * (S : ℤ) →
      -(2 * (S : ℤ)) ≤ n → n ≤ 2 * (S : ℤ) →
      z = (m : ℂ) + (n : ℂ) * Complex.I → z ∈ gridPoints S := by
    intro z m n hm1 hm2 hn1 hn2 hz
    unfold gridPoints
    simp only [Finset.mem_image, Finset.mem_product, Finset.mem_Icc]
    refine ⟨(m, n), Finset.mk_mem_product
      (Finset.mem_Icc.mpr ⟨hm1, hm2⟩) (Finset.mem_Icc.mpr ⟨hn1, hn2⟩), ?_⟩
    rw [hz]
  have haS' : (a : ℤ) ≤ S := by exact_mod_cast haS
  have hbS' : (b : ℤ) ≤ S := by exact_mod_cast hbS
  have hcS' : (c : ℤ) ≤ S := by exact_mod_cast hcS
  have hdS' : (d : ℤ) ≤ S := by exact_mod_cast hdS
  have hpgrid : pC ∈ gridPoints S := by
    apply hgrid pC ((a : ℤ) - d + b) ((b : ℤ) + c - a) <;> try omega
    rw [hpCdef]
    push_cast
    ring
  have hqgrid : qC ∈ gridPoints S := by
    apply hgrid qC ((a : ℤ) + d - b) ((b : ℤ) - c + a) <;> try omega
    rw [hqCdef]
    push_cast
    ring
  have hmid : (pC + qC) / 2 = (a : ℝ) + (b : ℝ) * Complex.I := by
    rw [hpCdef, hqCdef]
    apply Complex.ext <;> simp <;> ring
  have hdir : Complex.I * (qC - pC) / 2 =
      ((c : ℝ) - a) + ((d : ℝ) - b) * Complex.I := by
    rw [hpCdef, hqCdef]
    apply Complex.ext <;> simp <;> ring
  have hform : ∀ (u : ℂ) (t : ℝ), u ≠ 1 →
      (t : ℂ) * (u - 1) = Complex.I * (u + 1) →
      (qC - u * pC) / (1 - u) =
        ((a : ℝ) + ((c : ℝ) - a) * t) +
          ((b : ℝ) + ((d : ℝ) - b) * t) * Complex.I := by
    intro u t hu1 hkey
    have h1u : (1 : ℂ) - u ≠ 0 := sub_ne_zero.mpr (Ne.symm hu1)
    rw [div_eq_iff h1u]
    have hrhs : (((a : ℝ) + ((c : ℝ) - a) * t) +
          ((b : ℝ) + ((d : ℝ) - b) * t) * Complex.I) =
        (pC + qC) / 2 + (Complex.I * (qC - pC) / 2) * t := by
      calc (((a : ℝ) + ((c : ℝ) - a) * t) +
              ((b : ℝ) + ((d : ℝ) - b) * t) * Complex.I) =
            ((a : ℝ) + (b : ℝ) * Complex.I) +
              (((c : ℝ) - a) + ((d : ℝ) - b) * Complex.I) * t := by
            push_cast
            ring
        _ = (pC + qC) / 2 + (Complex.I * (qC - pC) / 2) * t := by
            rw [hmid, hdir]
    rw [hrhs, eq_comm]
    have ht1 : (t : ℂ) * (1 - u) = -Complex.I * (u + 1) := by
      linear_combination -hkey
    calc ((pC + qC) / 2 + (Complex.I * (qC - pC) / 2) * t) * (1 - u) =
          (pC + qC) / 2 * (1 - u) +
            (Complex.I * (qC - pC) / 2) * ((t : ℂ) * (1 - u)) := by ring
      _ = (pC + qC) / 2 * (1 - u) +
            (Complex.I * (qC - pC) / 2) * (-Complex.I * (u + 1)) := by
          rw [ht1]
      _ = (pC + qC) / 2 * (1 - u) + (qC - pC) / 2 * (u + 1) := by
          congr 1
          have hII : Complex.I * (-Complex.I) = 1 := by simp
          calc (Complex.I * (qC - pC) / 2) * (-Complex.I * (u + 1)) =
                (Complex.I * (-Complex.I)) * ((qC - pC) / 2 * (u + 1)) := by
                ring
            _ = (qC - pC) / 2 * (u + 1) := by rw [hII, one_mul]
      _ = qC - u * pC := by ring
  refine ⟨pC, hpgrid, qC, hqgrid, ?_⟩
  ext r
  constructor
  · intro hr
    obtain ⟨t, ht⟩ := hr
    set u : ℂ := ((t : ℂ) + Complex.I) / ((t : ℂ) - Complex.I) with hudef
    have hden : (t : ℂ) - Complex.I ≠ 0 := by
      intro h
      have h2 := congrArg Complex.im h
      simp only [Complex.sub_im, Complex.ofReal_im, Complex.I_im,
        Complex.zero_im] at h2
      norm_num at h2
    have hunorm : ‖u‖ = 1 := by
      rw [hudef, Complex.norm_div]
      have h1 : ‖(t : ℂ) + Complex.I‖ = ‖(t : ℂ) - Complex.I‖ := by
        apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
        rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
        simp [Complex.normSq_apply]
      rw [h1]
      exact div_self (norm_ne_zero_iff.mpr hden)
    have hu1 : u ≠ 1 := by
      intro h
      rw [hudef, div_eq_one_iff_eq hden] at h
      have h2 := congrArg Complex.im h
      simp only [Complex.add_im, Complex.sub_im, Complex.ofReal_im,
        Complex.I_im] at h2
      norm_num at h2
    have hkey : (t : ℂ) * (u - 1) = Complex.I * (u + 1) := by
      rw [hudef]
      field_simp
      ring
    have hcot : Real.cos (Complex.arg u / 2) /
        Real.sin (Complex.arg u / 2) = t := by
      have h1 := auxCotKey u hunorm hu1
      rw [← hkey] at h1
      have h2 : ((Real.cos (Complex.arg u / 2) /
          Real.sin (Complex.arg u / 2) : ℝ) : ℂ) = (t : ℂ) := by
        apply mul_right_cancel₀ (sub_ne_zero.mpr hu1)
        exact h1
      exact_mod_cast h2
    refine ⟨u, qC - u * pC, hunorm, hu1, by ring, ?_⟩
    rw [ht]
    unfold rhoParam
    simp only [hcot]
    have hcform := hform u t hu1 hkey
    rw [hcform]
    funext i
    fin_cases i <;> simp <;> ring
  · intro hr
    obtain ⟨u, bq, hunorm, hu1, hub, hrfl⟩ := hr
    set t : ℝ := Real.cos (Complex.arg u / 2) /
      Real.sin (Complex.arg u / 2) with htdef
    have hkey : (t : ℂ) * (u - 1) = Complex.I * (u + 1) :=
      auxCotKey u hunorm hu1
    have hbq : bq = qC - u * pC := by
      rw [← hub]
      ring
    refine ⟨t, ?_⟩
    rw [hrfl]
    unfold rhoParam
    simp only [← htdef]
    rw [hbq, hform u t hu1 hkey]
    funext i
    fin_cases i <;> simp <;> ring

end Sub.S9463
