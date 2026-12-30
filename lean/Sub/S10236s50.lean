import Mathlib
import Audit.A10236
import Audit.A10236s50

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10236s50

open Audit.A10236 (Design Col claim_50 rss)
open Audit.A10236s50 Matrix Finset

private theorem rss_minimizer {n p : ℕ} (Z : Design n p) (y : Col n) :
    ∃ a, ∀ b, rss (y - Z *ᵥ a) ≤ rss (y - Z *ᵥ b) := by
  let E := (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm
  let L := E.toLinearMap.comp Z.mulVecLin
  let U := LinearMap.range L
  obtain ⟨v, hv, he⟩ := U.exists_norm_eq_iInf_of_complete_subspace
    U.closed_of_finiteDimensional.isComplete (E y)
  obtain ⟨a, rfl⟩ := hv
  refine ⟨a, fun b => ?_⟩
  have hle : ‖E y - L a‖ ≤ ‖E y - L b‖ := by
    rw [he]
    exact ciInf_le (f := fun w : U => ‖E y - (w : EuclideanSpace ℝ (Fin n))‖)
      ⟨0, by rintro _ ⟨x, rfl⟩; exact norm_nonneg _⟩ ⟨L b, ⟨b, rfl⟩⟩
  have hm (w : Col p) : ‖E y - L w‖ ^ 2 = rss (y - Z *ᵥ w) := by
    rw [EuclideanSpace.norm_sq_eq]
    unfold rss
    exact sum_congr rfl fun i _ => by
      change ‖y i - (Z *ᵥ w) i‖ ^ 2 = (y i - (Z *ᵥ w) i)^2
      rw [Real.norm_eq_abs, sq_abs]
  rw [← hm, ← hm]
  exact pow_le_pow_left₀ (norm_nonneg _) hle 2

private theorem projection_to_cov (h : claim_50) : claim_1 := by
  intro n p k X y A _ hstd
  let Z : Design n p := Matrix.of fun i j => if j ∈ A then X i j else 0
  have hz (a : Col p) (i : Fin n) :
      (Z *ᵥ a) i = ∑ j ∈ A, X i j * a j := by
    simp only [Z, Matrix.mulVec, dotProduct, Matrix.of_apply, ite_mul, zero_mul]
    rw [← sum_filter]
    simp
  have cost (a : Col p) :
      rss (y - Z *ᵥ a) = ∑ i, (y i - ∑ j ∈ A, X i j * a j)^2 := by
    simp only [rss, Pi.sub_apply, hz]
  constructor
  · obtain ⟨a, ha⟩ := rss_minimizer Z y
    refine ⟨y - Z *ᵥ a, a, fun i => by rw [Pi.sub_apply, hz], fun b => ?_⟩
    rw [← cost, ← cost]
    exact ha b
  · rintro r ⟨a, hr, hmin⟩ j hj
    have ha : ∀ b, rss (y - Z *ᵥ a) ≤ rss (y - Z *ᵥ b) := by
      intro b
      rw [cost, cost]
      exact hmin b
    have hj0 := h n p Z y a ha j
    have hzero : (∑ i, r i * X i j) = 0 := by
      rw [← hj0]
      refine sum_congr rfl fun i _ => ?_
      rw [hr, Pi.sub_apply, hz, mul_comm]
      simp [Z, hj]
    have hmean := (hstd j).1
    have hsum : ∑ i, X i j = 0 := by
      by_cases hn : n = 0
      · subst n; simp
      exact (div_eq_zero_iff.mp hmean).resolve_right (by exact_mod_cast hn)
    unfold sampleCov
    simp only [hmean, sub_zero, sub_mul, sum_sub_distrib, ← mul_sum, hzero, hsum,
      mul_zero, sub_self, zero_div]
private def mirrored {n : ℕ} (x : Col n) : Col (n+n) := Fin.append x (-x)

private theorem mirror_mean {n : ℕ} (x : Col n) :
    sampleMean (mirrored x) = 0 := by
  unfold sampleMean
  rw [Fin.sum_univ_add]
  simp only [mirrored, Fin.append_left, Fin.append_right, Pi.neg_apply, sum_neg_distrib,
    add_neg_cancel, zero_div]

private theorem mirror_cov {n : ℕ} (u v : Col n) :
    sampleCov (mirrored u) (mirrored v) =
      (2 * ∑ i, u i * v i) / ((↑(n+n : ℕ) : ℝ) - 1) := by
  unfold sampleCov
  rw [mirror_mean, mirror_mean, Fin.sum_univ_add]
  simp only [mirrored, Fin.append_left, Fin.append_right, Pi.neg_apply, sub_zero, neg_mul_neg, two_mul]

private theorem mirror_loss {n : ℕ} (u v : Col n) (b : Fin 1 → ℝ) :
    (∑ i, (mirrored u i - ∑ j, mirrored v i * b j)^2) =
    2 * ∑ i, (u i - v i * b 0)^2 := by
  rw [Fin.sum_univ_add, two_mul]
  simp only [mirrored, Fin.append_left, Fin.append_right, Pi.neg_apply, Fin.sum_univ_one]
  congr 1
  exact sum_congr rfl fun i _ => by ring

private theorem cov_to_projection (h : claim_1) : claim_50 := by
  intro n d X y a ha j
  let x : Col n := X.col j
  let r := y - X *ᵥ a
  change ∑ i, x i * r i = 0
  by_cases hx : x = 0
  · simp [hx]
  have hn : 0 < n := by
    by_contra! hle
    have := Nat.eq_zero_of_le_zero hle
    subst n
    exact hx (funext fun i => Fin.elim0 i)
  have hD : 0 < (↑(n+n : ℕ) : ℝ) - 1 := by
    have hN : (1 : ℝ) ≤ n := by exact_mod_cast hn
    push_cast
    linarith
  let T := ∑ i, x i ^ 2
  have hT : 0 < T := by
    refine lt_of_le_of_ne (sum_nonneg fun i _ => sq_nonneg (x i)) ?_
    intro he
    apply hx
    funext i
    have hz := (sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg (x i)).mp he.symm i (mem_univ i)
    exact sq_eq_zero_iff.mp hz
  let c := Real.sqrt (((↑(n+n : ℕ) : ℝ) - 1) / (2 * T))
  let v : Col n := fun i => c * x i
  have hc : 0 < c := Real.sqrt_pos.mpr (div_pos hD (by positivity))
  have hstd : sampleStdDev (mirrored v) = 1 := by
    have hv : ∑ i, v i * v i = c^2 * T := by
      unfold T
      rw [mul_sum]
      exact sum_congr rfl fun i _ => by dsimp [v]; ring
    unfold sampleStdDev
    rw [mirror_cov, hv]
    have hc2 : c^2 = ((↑(n+n : ℕ) : ℝ) - 1) / (2*T) := Real.sq_sqrt (by positivity)
    rw [hc2, show 2 * (((↑(n+n : ℕ) : ℝ) - 1) / (2*T) * T) /
        ((↑(n+n : ℕ) : ℝ) - 1) = 1 by field_simp, Real.sqrt_one]
  let W : Fin (n+n) → Fin 1 → ℝ := fun i _ => mirrored v i
  have hfit : isOLSResidual W univ (mirrored r) (mirrored r) := by
    refine ⟨0, fun i => by simp, fun b => ?_⟩
    unfold W
    rw [mirror_loss, mirror_loss]
    simp only [Pi.zero_apply, mul_zero, sub_zero]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    have hb := ha (a + Pi.single j (c * b 0))
    rw [Matrix.mulVec_add, Matrix.mulVec_single] at hb
    refine hb.trans (le_of_eq ?_)
    unfold rss
    refine sum_congr rfl fun i _ => ?_
    change (y i - ((X *ᵥ a) i + x i * (c * b 0)))^2 =
      ((y i - (X *ᵥ a) i) - c * x i * b 0)^2
    ring
  have hzero := (h (n+n) 1 1 W (mirrored r) univ (by simp)
    (fun _ => ⟨mirror_mean v, hstd⟩)).2 (mirrored r) hfit 0 (mem_univ _)
  change sampleCov (mirrored r) (mirrored v) = 0 at hzero
  have hv : ∑ i, r i * v i = c * ∑ i, x i * r i := by
    rw [mul_sum]
    exact sum_congr rfl fun i _ => by dsimp [v]; ring
  rw [mirror_cov, hv] at hzero
  exact (mul_eq_zero.mp ((mul_eq_zero.mp ((div_eq_zero_iff.mp hzero).resolve_right hD.ne')).resolve_left
    (by norm_num))).resolve_left hc.ne'

theorem solution : Audit.A10236.claim_50 ↔ Audit.A10236s50.claim_1 :=
  ⟨projection_to_cov, cov_to_projection⟩

end Sub.S10236s50
