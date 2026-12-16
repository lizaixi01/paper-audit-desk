import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4499

open scoped BigOperators

def claim_1 : Prop :=
  ∀ (n : ℕ) (v : Fin n → ℂ),
    Matrix.permanent (fun i j => v i * star (v j)) =
      (Nat.factorial n : ℂ) * ∏ i, (Complex.normSq (v i) : ℂ)

theorem prove_claim_1 : claim_1 := by
  intro n v
  simp only [Matrix.permanent]
  have hterm : ∀ σ : Equiv.Perm (Fin n),
      (∏ i, (v (σ i) * star (v i))) = (∏ i, (Complex.normSq (v i) : ℂ)) := by
    intro σ
    calc
      (∏ i, (v (σ i) * star (v i))) = (∏ i, v (σ i)) * (∏ i, star (v i)) := by
        rw [Finset.prod_mul_distrib]
      _ = (∏ i, v i) * (∏ i, star (v i)) := by
        congr 1
        simpa using (Equiv.Perm.prod_comp σ Finset.univ v)
      _ = ∏ i, (v i * star (v i)) := by
        rw [Finset.prod_mul_distrib]
      _ = ∏ i, (Complex.normSq (v i) : ℂ) := by
        apply Finset.prod_congr rfl
        intro i hi
        simp [Complex.mul_conj, Complex.normSq]
  simp_rw [hterm]
  rw [Finset.sum_const]
  simp [Fintype.card_perm]

def claim_2 : Prop :=
  ∀ r : ℕ, 1 ≤ r →
    ((1 : ℝ) / (2 * r) <
        Real.eulerMascheroniConstant - ((harmonic (r - 1) : ℝ) - Real.log r)) ∧
    (Real.eulerMascheroniConstant - ((harmonic (r - 1) : ℝ) - Real.log r) <
        (r + 2 : ℝ) / (2 * r * (r + 1)))

private theorem log_lo (x : ℝ) (hx : 0 < x) : 2*x/(2+x) < Real.log (1+x) := by
  let f : ℝ → ℝ := fun y => Real.log (1+y) - 2*y/(2+y)
  have df (y : ℝ) (hy : 0 ≤ y) :
      HasDerivAt f (y^2 / ((1+y)*(2+y)^2)) y := by
    have h1 : 0 < 1+y := by positivity
    have h2 : 0 < 2+y := by positivity
    have d := hasDerivAt_id' y
    have dl := (d.const_add 1).log h1.ne'
    have dq := (d.const_mul 2).fun_div (d.const_add 2) h2.ne'
    refine (dl.sub dq).congr_deriv ?_
    field_simp
    ring
  have inc : StrictMonoOn f (Set.Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici _) (fun y hy =>
      (df y hy).continuousAt.continuousWithinAt) ?_
    intro y hy
    rw [interior_Ici, Set.mem_Ioi] at hy
    rw [(df y hy.le).deriv]
    positivity
  have h : f 0 < f x := inc (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx.le) hx
  have h0 : f 0 = 0 := by simp [f]
  rw [h0] at h
  exact sub_pos.mp h

private theorem log_hi (x : ℝ) (hx : 0 < x) : Real.log (1+x) < x*(2+x)/(2*(1+x)) := by
  let f : ℝ → ℝ := fun y => y*(2+y)/(2*(1+y)) - Real.log (1+y)
  have df (y : ℝ) (hy : 0 ≤ y) :
      HasDerivAt f (y^2 / (2*(1+y)^2)) y := by
    have h1 : 0 < 1+y := by positivity
    have h2 : 0 < 2*(1+y) := by positivity
    have d := hasDerivAt_id' y
    have dl := (d.const_add 1).log h1.ne'
    have dq := (d.fun_mul (d.const_add 2)).fun_div ((d.const_add 1).const_mul 2) h2.ne'
    refine (dq.sub dl).congr_deriv ?_
    field_simp
    ring
  have inc : StrictMonoOn f (Set.Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici _) (fun y hy =>
      (df y hy).continuousAt.continuousWithinAt) ?_
    intro y hy
    rw [interior_Ici, Set.mem_Ioi] at hy
    rw [(df y hy.le).deriv]
    positivity
  have h : f 0 < f x := inc (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx.le) hx
  have h0 : f 0 = 0 := by simp [f]
  rw [h0] at h
  exact sub_pos.mp h

open Filter
open scoped Topology

private theorem log_step (x : ℝ) (hx : 0 < x) :
    (1 / (x+1) + (1/2) / (x+1) - (1/2) / (x+1+1) <
      Real.log (x+1) - Real.log x) ∧
    (Real.log (x+1) - Real.log x <
      1 / (x+1) + (1/2) / x - (1/2) / (x+1)) := by
  rw [← Real.log_div (by positivity) hx.ne',
    show (x+1)/x = 1 + 1/x by field_simp]
  constructor
  · apply lt_trans _ (log_lo (1/x) (by positivity))
    field_simp
    linarith
  · apply lt_of_lt_of_eq (log_hi (1/x) (by positivity))
    field_simp
    ring

private noncomputable def adjusted (d n : ℕ) : ℝ :=
  (harmonic n : ℝ) - Real.log n - (1/2 : ℝ) / ((n+d : ℕ) : ℝ)

private theorem adjusted_limit (d : ℕ) :
    Tendsto (fun n : ℕ => adjusted d (n+1)) atTop (𝓝 Real.eulerMascheroniConstant) := by
  have ht : Tendsto (fun n : ℕ => (1/2 : ℝ) / ((n+d : ℕ) : ℝ)) atTop (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat (1/2 : ℝ)).comp (tendsto_add_atTop_nat d)
  have hh := (Real.tendsto_harmonic_sub_log.sub ht).comp (tendsto_add_atTop_nat 1)
  rw [sub_zero] at hh
  exact hh

private theorem adjusted_step (n : ℕ) (hn : 0 < n) :
    adjusted 0 n < adjusted 0 (n+1) ∧ adjusted 1 (n+1) < adjusted 1 n := by
  obtain ⟨hl, hu⟩ := log_step n (by exact_mod_cast hn)
  unfold adjusted
  rw [harmonic_succ]
  simp only [Nat.add_zero, Rat.cast_add, Rat.cast_inv, Rat.cast_natCast,
    Rat.cast_one, Nat.cast_add_one]
  rw [one_div] at hl hu
  constructor
  · linarith only [hu]
  · linarith only [hl]

private theorem gamma_between (n : ℕ) :
    adjusted 0 (n+1) < Real.eulerMascheroniConstant ∧
      Real.eulerMascheroniConstant < adjusted 1 (n+1) := by
  have inc : StrictMono (fun k : ℕ => adjusted 0 (k+1)) :=
    strictMono_nat_of_lt_succ fun k => (adjusted_step (k+1) (by omega)).1
  have dec : StrictAnti (fun k : ℕ => adjusted 1 (k+1)) :=
    strictAnti_nat_of_succ_lt fun k => (adjusted_step (k+1) (by omega)).2
  exact ⟨(inc (Nat.lt_succ_self n)).trans_le
    (inc.monotone.ge_of_tendsto (adjusted_limit 0) _),
    lt_of_le_of_lt (dec.antitone.le_of_tendsto (adjusted_limit 1) _) (dec (Nat.lt_succ_self n))⟩

theorem prove_claim_2 : claim_2 := by
  intro r hr
  have hb := gamma_between (r-1)
  rw [Nat.sub_add_cancel hr] at hb
  have hh : (harmonic r : ℝ) = (harmonic (r-1) : ℝ) + 1 / (r : ℝ) := by
    have h := harmonic_succ (r-1)
    rw [Nat.sub_add_cancel hr] at h
    rw [h, Rat.cast_add, Rat.cast_inv, Rat.cast_natCast, one_div]
  have hp : (0 : ℝ) < r := by exact_mod_cast hr
  unfold adjusted at hb
  rw [Nat.add_zero, Nat.cast_add_one, hh] at hb
  have lo : (1 : ℝ) / r - (1/2) / r = 1 / (2*r) := by
    field_simp
    ring
  have hi : (1 : ℝ) / r - (1/2) / (r+1) = (r+2) / (2*r*(r+1)) := by
    field_simp
    ring
  constructor
  · linarith only [hb.1, lo]
  · linarith only [hb.2, hi]

end Audit.A4499
