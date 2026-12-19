import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A7474

open scoped BigOperators

/-- Lemma 1（Jensen 公式）：f 在闭圆盘 |z - a| ≤ R 上解析、f(a) ≠ 0，
圆盘内零点（按重数）为 z_1, ..., z_n，记 r_k = |z_k - a|，则
log(R^n / |r_1 ... r_n|) = (1/2π) ∫_0^{2π} log |f(a + R e^{iφ})| dφ - log |f(a)|。 -/
def claim_4 : Prop :=
  ∀ (f : ℂ → ℂ) (a : ℂ) (R : ℝ) (n : ℕ) (z : Fin n → ℂ),
    0 < R →
    AnalyticOnNhd ℂ f (Metric.closedBall a R) →
    f a ≠ 0 →
    (∀ k : Fin n, ‖z k - a‖ < R) →
    (∀ k : Fin n, f (z k) = 0) →
    (∀ u : ℂ, MeromorphicOn.divisor f (Metric.closedBall a R) u =
      ((Finset.univ.filter (fun k => z k = u)).card : ℤ)) →
    Real.log (R ^ n / ∏ k : Fin n, ‖z k - a‖) =
      (∫ φ in (0 : ℝ)..(2 * Real.pi),
        Real.log ‖f (a + (R : ℂ) * Complex.exp ((φ : ℂ) * Complex.I))‖) / (2 * Real.pi) -
        Real.log ‖f a‖

theorem prove_claim_4 : claim_4 := by
  intro f a R n z hR hf hfa hzin hz0 hdiv
  have hRne : R ≠ 0 := ne_of_gt hR
  have hzne : ∀ k : Fin n, z k ≠ a := fun k hk => hfa (by rw [← hk]; exact hz0 k)
  have hf' : AnalyticOnNhd ℂ f (Metric.closedBall a |R|) := by
    simpa [abs_of_pos hR] using hf
  have hJ := AnalyticOnNhd.circleAverage_log_norm hf' hfa
  rw [abs_of_pos hR] at hJ
  set G : ℂ → ℝ := fun u => Real.log (R * ‖a - u‖⁻¹) with hG
  have hsupp : Function.support (fun u : ℂ =>
      ((MeromorphicOn.divisor f (Metric.closedBall a R) u : ℤ) : ℝ) * G u) ⊆
      ↑(Finset.univ.image z) := by
    intro u hu
    simp only [Function.mem_support, ne_eq, mul_eq_zero, not_or] at hu
    obtain ⟨hD, -⟩ := hu
    by_contra hmem
    apply hD
    rw [hdiv u]
    have hcard : (Finset.univ.filter (fun k : Fin n => z k = u)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro k _
      exact fun hku => hmem (by
        simp only [Finset.mem_coe, Finset.mem_image, Finset.mem_univ, true_and]
        exact ⟨k, hku⟩)
    rw [hcard]
    norm_num
  have hsum : (∑ᶠ u : ℂ,
      ((MeromorphicOn.divisor f (Metric.closedBall a R) u : ℤ) : ℝ) * G u)
      = ∑ k : Fin n, G (z k) := by
    rw [finsum_eq_sum_of_support_subset _ hsupp]
    have h1 : ∀ u ∈ Finset.univ.image z,
        ((MeromorphicOn.divisor f (Metric.closedBall a R) u : ℤ) : ℝ) * G u
          = ∑ k ∈ Finset.univ.filter (fun k : Fin n => z k = u), G (z k) := by
      intro u hu
      rw [hdiv u]
      have hsum_eq : (∑ k ∈ Finset.univ.filter (fun k : Fin n => z k = u), G (z k))
          = ∑ k ∈ Finset.univ.filter (fun k : Fin n => z k = u), G u := by
        apply Finset.sum_congr rfl
        intro k hk
        rw [Finset.mem_filter] at hk
        rw [hk.2]
      rw [hsum_eq, Finset.sum_const, nsmul_eq_mul]
      push_cast
      ring
    rw [Finset.sum_congr rfl h1]
    exact Finset.sum_fiberwise_of_maps_to
      (s := Finset.univ) (t := Finset.univ.image z) (g := z) (f := fun k => G (z k))
      (fun i _ => Finset.mem_image_of_mem z (Finset.mem_univ i))
  have hprod : (∑ k : Fin n, G (z k)) = Real.log (R ^ n / ∏ k : Fin n, ‖z k - a‖) := by
    have hne : ∀ k : Fin n, R * ‖a - z k‖⁻¹ ≠ 0 := by
      intro k
      apply mul_ne_zero hRne
      apply inv_ne_zero
      rw [norm_ne_zero_iff]
      exact sub_ne_zero.mpr (fun h => hzne k h.symm)
    rw [← Real.log_prod (s := Finset.univ) (fun x _ => hne x)]
    congr 1
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Finset.prod_inv_distrib]
    simp only [norm_sub_rev]
    rw [div_eq_mul_inv]
  have hca : Real.circleAverage (fun x => Real.log ‖f x‖) a R =
      (∫ φ in (0 : ℝ)..(2 * Real.pi),
        Real.log ‖f (a + (R : ℂ) * Complex.exp ((φ : ℂ) * Complex.I))‖) / (2 * Real.pi) := by
    rw [Real.circleAverage_def]
    simp only [circleMap, smul_eq_mul, ← div_eq_inv_mul]
  have key : Real.log (R ^ n / ∏ k : Fin n, ‖z k - a‖)
      = Real.circleAverage (fun x => Real.log ‖f x‖) a R - Real.log ‖f a‖ := by
    rw [← hprod, ← hsum, hJ]
    ring
  rw [key, hca]

end Audit.A7474
