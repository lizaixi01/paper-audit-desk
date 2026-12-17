import Mathlib
import Audit.A3064
import Audit.A3064s21

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3064s21

open PowerSeries

private abbrev SeriesWithFunction := PowerSeries ℂ × (ℂ → ℂ)

private noncomputable def exponentialPair (a : ℂ) : SeriesWithFunction :=
  (rescale a (exp ℂ), fun x => Complex.exp (a * x))

private noncomputable def exponentialSpan : Submodule ℂ SeriesWithFunction :=
  Submodule.span ℂ (Set.range exponentialPair)

private theorem exponential_mem (a : ℂ) : exponentialPair a ∈ exponentialSpan :=
  Submodule.subset_span ⟨a,rfl⟩

private theorem exponential_zero : exponentialPair 0 = 1 := by
  apply Prod.ext
  · change rescale 0 (exp ℂ) = 1
    rw [rescale_zero_apply, constantCoeff_exp, map_one]
  · funext x
    change Complex.exp (0 * x) = 1
    rw [zero_mul, Complex.exp_zero]

private theorem exponential_mul (a b : ℂ) :
    exponentialPair a * exponentialPair b = exponentialPair (a + b) := by
  apply Prod.ext
  · exact exp_mul_exp_eq_exp_add a b
  · funext x
    change Complex.exp (a * x) * Complex.exp (b * x) = Complex.exp ((a + b) * x)
    rw [add_mul, Complex.exp_add]

set_option maxHeartbeats 100000 in
private theorem exponential_mul_mem {p q : SeriesWithFunction}
    (hp : p ∈ exponentialSpan) (hq : q ∈ exponentialSpan) : p * q ∈ exponentialSpan := by
  refine Submodule.span_induction₂ (p := fun x y _ _ => x * y ∈ exponentialSpan)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ hp hq
  · rintro _ _ ⟨a,rfl⟩ ⟨b,rfl⟩
    rw [exponential_mul]
    exact exponential_mem (a + b)
  · intro y _
    rw [zero_mul]
    exact exponentialSpan.zero_mem
  · intro x _
    rw [mul_zero]
    exact exponentialSpan.zero_mem
  · intro x y z _ _ _ hx hy
    rw [add_mul]
    exact exponentialSpan.add_mem hx hy
  · intro x y z _ _ _ hy hz
    rw [mul_add]
    exact exponentialSpan.add_mem hy hz
  · intro c x y _ _ h
    rw [smul_mul_assoc]
    exact exponentialSpan.smul_mem c h
  · intro c x y _ _ h
    rw [mul_smul_comm]
    exact exponentialSpan.smul_mem c h

private theorem exponential_pow_mem {p : SeriesWithFunction}
    (hp : p ∈ exponentialSpan) (k : ℕ) : p ^ k ∈ exponentialSpan := by
  induction k with
  | zero => rw [pow_zero, ← exponential_zero]; exact exponential_mem 0
  | succ k hi => rw [pow_succ]; exact exponential_mul_mem hi hp

private theorem constant_pair_mem (r : ℂ) :
    ((PowerSeries.C r, fun _ : ℂ => r) : SeriesWithFunction) ∈ exponentialSpan := by
  have h := exponentialSpan.smul_mem r (exponential_mem 0)
  rw [exponential_zero] at h
  have e : r • (1 : SeriesWithFunction) = (PowerSeries.C r, fun _ : ℂ => r) := by
    apply Prod.ext
    · exact (Algebra.algebraMap_eq_smul_one r).symm.trans PowerSeries.C_eq_algebraMap.symm
    · funext x
      change r * 1 = r
      exact mul_one _
  rw [e] at h
  exact h

private theorem scaled_exponential_mem (r a : ℂ) :
    ((PowerSeries.C r * rescale a (exp ℂ),
      fun x => r * Complex.exp (a * x)) : SeriesWithFunction) ∈ exponentialSpan := by
  have h := exponentialSpan.smul_mem r (exponential_mem a)
  change ((r • rescale a (exp ℂ), fun x => r * Complex.exp (a * x)) : SeriesWithFunction)
    ∈ exponentialSpan at h
  rw [Algebra.smul_def, ← PowerSeries.C_eq_algebraMap] at h
  exact h

set_option maxHeartbeats 100000 in
private theorem exponential_deriv (n : ℕ) {p : SeriesWithFunction} (hp : p ∈ exponentialSpan) :
    ContDiff ℂ ⊤ p.2 ∧ iteratedDeriv n p.2 0 = (n.factorial : ℂ) * coeff n p.1 := by
  refine Submodule.span_induction
    (p := fun x _ => ContDiff ℂ ⊤ x.2 ∧
      iteratedDeriv n x.2 0 = (n.factorial : ℂ) * coeff n x.1) ?_ ?_ ?_ ?_ hp
  · rintro _ ⟨a,rfl⟩
    refine ⟨(contDiff_const.mul contDiff_id).cexp,?_⟩
    change iteratedDeriv n (fun x : ℂ => Complex.exp (a * x)) 0 =
      (n.factorial : ℂ) * coeff n (rescale a (exp ℂ))
    have hn : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    rw [iteratedDeriv_cexp_const_mul]
    change a ^ n * Complex.exp (a * 0) = (n.factorial : ℂ) * coeff n (rescale a (exp ℂ))
    rw [mul_zero, Complex.exp_zero, mul_one, coeff_rescale, coeff_exp,
      map_div₀, map_one, map_natCast, one_div,
      mul_left_comm, mul_inv_cancel₀ hn, mul_one]
  · refine ⟨contDiff_const,?_⟩
    change iteratedDeriv n (fun _ : ℂ => (0 : ℂ)) 0 =
      (n.factorial : ℂ) * coeff n (0 : PowerSeries ℂ)
    rw [iteratedDeriv_const, map_zero, mul_zero]
    exact ite_self _
  · intro x y _ _ hx hy
    refine ⟨hx.1.add hy.1,?_⟩
    change iteratedDeriv n (x.2 + y.2) 0 = (n.factorial : ℂ) * coeff n (x.1 + y.1)
    rw [iteratedDeriv_add (hx.1.of_le le_top).contDiffAt (hy.1.of_le le_top).contDiffAt,
      hx.2, hy.2, map_add, mul_add]
  · intro a x _ hx
    refine ⟨contDiff_const.smul hx.1,?_⟩
    change iteratedDeriv n (a • x.2) 0 = (n.factorial : ℂ) * coeff n (a • x.1)
    rw [iteratedDeriv_const_smul_field, hx.2, coeff_smul, smul_eq_mul, smul_eq_mul,
      mul_left_comm]

private theorem scaled_coefficient (n : ℕ) (d : ℂ) {p : SeriesWithFunction}
    (hp : p ∈ exponentialSpan) :
    iteratedDeriv n (fun t => p.2 t / d) 0 =
      (n.factorial : ℂ) * coeff n (d⁻¹ • p.1) := by
  have h := (exponential_deriv n (exponentialSpan.smul_mem d⁻¹ hp)).2
  have he : (fun t => p.2 t / d) = fun t => d⁻¹ * p.2 t := by
    funext t
    rw [div_eq_mul_inv, mul_comm]
  rw [he]
  exact h

private theorem exponential_positive_scale (a : ℂ) :
    ((PowerSeries.C a * exp ℂ, fun x => a * Complex.exp x) : SeriesWithFunction) ∈
      exponentialSpan := by
  have h := scaled_exponential_mem a 1
  have hs : rescale (1 : ℂ) (exp ℂ) = exp ℂ := by
    rw [rescale_one]
    rfl
  have hf : (fun x : ℂ => a * Complex.exp (1 * x)) = fun x => a * Complex.exp x := by
    funext x
    rw [one_mul]
  rw [hs, hf] at h
  exact h

private theorem exponential_negative_scale (b : ℂ) :
    ((PowerSeries.C b * rescale (-1) (exp ℂ), fun x => b * Complex.exp (-x)) :
       SeriesWithFunction) ∈ exponentialSpan := by
  have h := scaled_exponential_mem b (-1)
  have hf : (fun x : ℂ => b * Complex.exp ((-1) * x)) = fun x => b * Complex.exp (-x) := by
    funext x
    rw [neg_one_mul]
  rw [hf] at h
  exact h

set_option maxHeartbeats 100000 in
private theorem two_exponentials (n k : ℕ) (a b c d : ℂ) :
    iteratedDeriv n (fun t => (a * Complex.exp t + b * Complex.exp (-t) + c) ^ k / d) 0 =
      (n.factorial : ℂ) * coeff n (d⁻¹ •
        (PowerSeries.C a * exp ℂ + PowerSeries.C b * rescale (-1) (exp ℂ) + PowerSeries.C c) ^ k) :=
  scaled_coefficient n d (exponential_pow_mem
    (exponentialSpan.add_mem (exponentialSpan.add_mem
      (exponential_positive_scale a) (exponential_negative_scale b)) (constant_pair_mem c)) k)


private theorem second_sequence_derivative (n k : ℕ) (a : ℂ) :
    Audit.A3064.y2 n k a = iteratedDeriv n
      (fun t => (a * Complex.exp t + a⁻¹ * Complex.exp (-t) + 2) ^ k /
        ((2 * k).factorial : ℂ)) 0 := by
  unfold Audit.A3064.y2 Audit.A3064.egf_coeff Audit.A3064.F_y2
  have h := two_exponentials n k a a⁻¹ 2 ((2 * k).factorial : ℂ)
  rw [map_ofNat] at h
  exact h.symm

private theorem central_sequence_derivative (n k : ℕ) :
    Audit.A3064.T_nk n k =
      iteratedDeriv (2 * n) (fun t : ℂ =>
        (Complex.exp t + Complex.exp (-t) - 2) ^ k / ((2 * k).factorial : ℂ)) 0 := by
  unfold Audit.A3064.T_nk Audit.A3064.egf_coeff Audit.A3064.F_C
  have h := two_exponentials (2 * n) k 1 1 (-2) ((2 * k).factorial : ℂ)
  have hs : PowerSeries.C (1 : ℂ) * exp ℂ + PowerSeries.C (1 : ℂ) * rescale (-1) (exp ℂ) +
      PowerSeries.C (-2 : ℂ) = exp ℂ + rescale (-1) (exp ℂ) - 2 := by
    rw [map_one, one_mul, one_mul, map_neg, map_ofNat, sub_eq_add_neg]
  have hf : (fun t : ℂ =>
        (1 * Complex.exp t + 1 * Complex.exp (-t) + (-2)) ^ k / ((2 * k).factorial : ℂ)) =
      (fun t => (Complex.exp t + Complex.exp (-t) - 2) ^ k / ((2 * k).factorial : ℂ)) := by
    funext t
    rw [one_mul, one_mul, sub_eq_add_neg]
  rw [hs, hf] at h
  rw [inv_one, map_one, one_mul, one_mul]
  exact h.symm

set_option maxHeartbeats 100000 in
theorem solution : Audit.A3064.claim_21 ↔ Audit.A3064s21.claim_1 := by
  have hy : Audit.A3064.y2 = Audit.A3064s21.y2 := by
    funext n k a
    exact second_sequence_derivative n k a
  have hc : Audit.A3064.T_nk = Audit.A3064s21.centralFactorialT := by
    funext n k
    exact central_sequence_derivative n k
  unfold Audit.A3064.claim_21 Audit.A3064s21.claim_1
  rw [hy, hc]

end Sub.S3064s21
