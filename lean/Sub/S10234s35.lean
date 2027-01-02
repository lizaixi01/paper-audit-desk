import Mathlib
import Audit.A10234
import Audit.A10234s35

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10234s35

open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators ENNReal
open Audit.A10234 Audit.A10234s35

private lemma eNorm_eq_norm {p : ℕ} (x : EuclidVec p) :
    Audit.A10234s35.eNorm p x = ‖(EuclideanSpace.equiv (Fin p) ℝ).symm x‖ := by
  simp only [Audit.A10234s35.eNorm, EuclideanSpace.norm_eq, Real.norm_eq_abs, sq_abs]
  rfl

private lemma eDist_eq_dist {p : ℕ} (x y : EuclidVec p) :
    eDist p x y =
      dist ((EuclideanSpace.equiv (Fin p) ℝ).symm x) ((EuclideanSpace.equiv (Fin p) ℝ).symm y) := by
  rw [dist_eq_norm, eDist, eNorm_eq_norm]
  rfl

private lemma sum4_cross4_eq_rawKernel {p q n : ℕ}
    (X : Fin n → Vec p) (Y : Fin n → Vec q) :
    (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
      cross4 (X i, Y i) (X j, Y j) (X k, Y k) (X l, Y l)) =
    (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
      (dist (X i) (X j) * dist (Y i) (Y j) +
       dist (X i) (X j) * dist (Y k) (Y l) -
       2 * (dist (X i) (X j) * dist (Y i) (Y k)))) := by
  have h2 : (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
      dist (X i) (X j) * dist (Y k) (Y j)) =
      (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
      dist (X i) (X j) * dist (Y i) (Y k)) := by
    rw [sum_comm]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
    rw [dist_comm (X j) (X i), dist_comm (Y k) (Y i)]
  have h3 : (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
      dist (X i) (X j) * dist (Y i) (Y l)) =
      (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
      dist (X i) (X j) * dist (Y i) (Y k)) := by
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [sum_comm]
  simp only [cross4, mul_sub, mul_add]
  simp only [sum_sub_distrib, sum_add_distrib]
  have h2m : (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
      2 * (dist (X i) (X j) * dist (Y i) (Y k))) =
      2 * ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
      dist (X i) (X j) * dist (Y i) (Y k) := by
    simp only [← mul_sum]
  rw [h2m, h2, h3]; ring

private lemma emp_eq_vnSq {p q n : ℕ}
    (Xs : Fin n → EuclidVec p) (Ys : Fin n → EuclidVec q) :
    emp
      (distTab (fun i => (EuclideanSpace.equiv (Fin p) ℝ).symm (Xs i)))
      (distTab (fun i => (EuclideanSpace.equiv (Fin q) ℝ).symm (Ys i))) =
    VnSq p q n Xs Ys := by
  have hdc : ∀ (d : ℕ) (Zs : Fin n → EuclidVec d) (i j : Fin n),
      dc (distTab (fun k => (EuclideanSpace.equiv (Fin d) ℝ).symm (Zs k))) i j =
      centeredEntry d n Zs i j := by
    intro d Zs i j
    simp only [dc, mean2, avg, distTab,
      centeredEntry, rowMean, colMean,
      grandMean, eDist_eq_dist, div_eq_inv_mul, ← mul_sum, one_mul, sq, mul_inv]
    ring
  simp only [emp, rawProd, mean2, avg,
    VnSq, hdc, div_eq_inv_mul, ← mul_sum, one_mul, sq, mul_inv]
  ring

private lemma rawKernel_sum_eq_avg_cross4 {p q n : ℕ} (hn : 0 < n)
    (Xs : Fin n → EuclidVec p) (Ys : Fin n → EuclidVec q) :
    (1 / (n : ℝ) ^ 4) *
      (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
        rawKernel p q (Xs i, Ys i) (Xs j, Ys j) (Xs k, Ys k) (Xs l, Ys l)) =
    avg (fun i => avg (fun j =>
      avg (fun k => avg (fun l =>
        cross4
          ((EuclideanSpace.equiv (Fin p) ℝ).symm (Xs i), (EuclideanSpace.equiv (Fin q) ℝ).symm (Ys i))
          ((EuclideanSpace.equiv (Fin p) ℝ).symm (Xs j), (EuclideanSpace.equiv (Fin q) ℝ).symm (Ys j))
          ((EuclideanSpace.equiv (Fin p) ℝ).symm (Xs k), (EuclideanSpace.equiv (Fin q) ℝ).symm (Ys k))
          ((EuclideanSpace.equiv (Fin p) ℝ).symm (Xs l), (EuclideanSpace.equiv (Fin q) ℝ).symm (Ys l)))))) := by
  have hne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  simp only [avg, ← sum_div, div_div, rawKernel, eDist_eq_dist]
  rw [sum4_cross4_eq_rawKernel]
  field_simp [hne]

private lemma memLp_two_of_integrable_sq {p : ℕ} {μ : Measure (Vec p)}
    (h1 : Integrable (fun x : Vec p => ‖x‖ ^ 2) μ) :
    MemLp id 2 μ := by
  rw [memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id]
  exact h1

private lemma integrable_norm_of_memLp_two {p : ℕ} {μ : Measure (Vec p)}
    [IsProbabilityMeasure μ] (h : MemLp id 2 μ) :
    Integrable (fun x : Vec p => ‖x‖) μ :=
  memLp_one_iff_integrable.mp (h.mono_exponent (by norm_num : (1 : ℝ≥0∞) ≤ 2)).norm

private lemma integrable_dist_left {p : ℕ} {μ : Measure (Vec p)}
    [IsProbabilityMeasure μ] (h1 : Integrable (fun x : Vec p => ‖x‖) μ)
    (x0 : Vec p) :
    Integrable (fun x : Vec p => dist x0 x) μ := by
  refine ((integrable_const ‖x0‖).add h1).mono' (continuous_const.dist continuous_id).aestronglyMeasurable ?_
  filter_upwards with x
  rw [Real.norm_of_nonneg dist_nonneg]
  exact dist_le_norm_add_norm x0 x

private lemma integrable_dom {p q : ℕ}
    {μ : Measure (Vec p)} {ν : Measure (Vec q)}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : Integrable (fun x : Vec p => ‖x‖) μ)
    (hν : Integrable (fun y : Vec q => ‖y‖) ν)
    (x0 : Vec p) (y0 : Vec q) :
    Integrable (fun w : (Pairs p q × Pairs p q) × Pairs p q =>
      (‖x0‖ + ‖w.1.1.1‖ + ‖w.1.2.1‖ + ‖w.2.1‖) * (‖y0‖ + ‖w.1.1.2‖ + ‖w.1.2.2‖ + ‖w.2.2‖))
      (((μ.prod ν).prod (μ.prod ν)).prod (μ.prod ν)) := by
  let π := μ.prod ν
  have hX : Integrable (fun z : Pairs p q => ‖z.1‖) π := hμ.comp_fst ν
  have hY : Integrable (fun z : Pairs p q => ‖z.2‖) π := hν.comp_snd μ
  have hXY : Integrable (fun z : Pairs p q => ‖z.1‖ * ‖z.2‖) π := hμ.mul_prod hν
  have hY3 : Integrable (fun w : (Pairs p q × Pairs p q) × Pairs p q =>
      ‖y0‖ + ‖w.1.1.2‖ + ‖w.1.2.2‖ + ‖w.2.2‖) ((π.prod π).prod π) :=
    ((((integrable_const _).add (hY.comp_fst π)).add (hY.comp_snd π)).comp_fst π).add (hY.comp_snd (π.prod π))
  have t1 : Integrable (fun w : (Pairs p q × Pairs p q) × Pairs p q =>
      ‖w.1.1.1‖ * ‖w.1.1.2‖) ((π.prod π).prod π) := (hXY.comp_fst π).comp_fst π
  have t2 : Integrable (fun w : (Pairs p q × Pairs p q) × Pairs p q =>
      ‖w.1.2.1‖ * ‖w.1.2.2‖) ((π.prod π).prod π) := (hXY.comp_snd π).comp_fst π
  have t3 : Integrable (fun w : (Pairs p q × Pairs p q) × Pairs p q =>
      ‖w.2.1‖ * ‖w.2.2‖) ((π.prod π).prod π) := hXY.comp_snd (π.prod π)
  have m12 : Integrable (fun w : Pairs p q × Pairs p q =>
      ‖w.1.1‖ * ‖w.2.2‖) (π.prod π) := hX.mul_prod hY
  have m21 : Integrable (fun w : Pairs p q × Pairs p q =>
      ‖w.2.1‖ * ‖w.1.2‖) (π.prod π) := by simpa [mul_comm] using hY.mul_prod hX
  have c01 := hY3.const_mul ‖x0‖
  have c10 : Integrable (fun w : (Pairs p q × Pairs p q) × Pairs p q =>
      (‖w.1.1.1‖ + ‖w.1.2.1‖ + ‖w.2.1‖) * ‖y0‖) ((π.prod π).prod π) :=
    (((hX.comp_fst π).add (hX.comp_snd π)).comp_fst π |>.add (hX.comp_snd (π.prod π))).mul_const _
  have p1 : Integrable (fun w : (Pairs p q × Pairs p q) × Pairs p q =>
      (‖w.1.1.1‖ + ‖w.1.2.1‖) * ‖w.2.2‖) ((π.prod π).prod π) :=
    ((hX.comp_fst π).add (hX.comp_snd π)).mul_prod hY
  have p2 : Integrable (fun w : (Pairs p q × Pairs p q) × Pairs p q =>
      ‖w.2.1‖ * (‖w.1.1.2‖ + ‖w.1.2.2‖)) ((π.prod π).prod π) := by
    simpa [mul_comm] using ((hY.comp_fst π).add (hY.comp_snd π)).mul_prod hX
  have heq : (fun w : (Pairs p q × Pairs p q) × Pairs p q =>
      (‖x0‖ + ‖w.1.1.1‖ + ‖w.1.2.1‖ + ‖w.2.1‖) * (‖y0‖ + ‖w.1.1.2‖ + ‖w.1.2.2‖ + ‖w.2.2‖)) =
    (fun w =>
      ‖x0‖ * (‖y0‖ + ‖w.1.1.2‖ + ‖w.1.2.2‖ + ‖w.2.2‖) +
      (‖w.1.1.1‖ + ‖w.1.2.1‖ + ‖w.2.1‖) * ‖y0‖ +
      (‖w.1.1.1‖ * ‖w.1.1.2‖ + ‖w.1.2.1‖ * ‖w.1.2.2‖ + ‖w.2.1‖ * ‖w.2.2‖) +
      (‖w.1.1.1‖ * ‖w.1.2.2‖ + ‖w.1.2.1‖ * ‖w.1.1.2‖) +
      ((‖w.1.1.1‖ + ‖w.1.2.1‖) * ‖w.2.2‖ + ‖w.2.1‖ * (‖w.1.1.2‖ + ‖w.1.2.2‖))) := by
    funext w; ring
  rw [heq]
  exact (((c01.add c10).add ((t1.add t2).add t3)).add ((m12.comp_fst π).add (m21.comp_fst π))).add (p1.add p2)

private lemma cross4_le_dom {p q : ℕ} (z0 z1 z2 z3 : Pairs p q) :
    ‖cross4 z0 z1 z2 z3‖ ≤
      4 * ((‖z0.1‖ + ‖z1.1‖ + ‖z2.1‖ + ‖z3.1‖) * (‖z0.2‖ + ‖z1.2‖ + ‖z2.2‖ + ‖z3.2‖)) := by
  have hX : 0 ≤ ‖z0.1‖ + ‖z1.1‖ + ‖z2.1‖ + ‖z3.1‖ := by positivity
  have hx : dist z0.1 z1.1 ≤ ‖z0.1‖ + ‖z1.1‖ + ‖z2.1‖ + ‖z3.1‖ := by
    linarith [dist_le_norm_add_norm z0.1 z1.1, norm_nonneg z2.1, norm_nonneg z3.1]
  have hy1 : dist z0.2 z1.2 ≤ ‖z0.2‖ + ‖z1.2‖ + ‖z2.2‖ + ‖z3.2‖ := by
    linarith [dist_le_norm_add_norm z0.2 z1.2, norm_nonneg z2.2, norm_nonneg z3.2]
  have hy2 : dist z2.2 z1.2 ≤ ‖z0.2‖ + ‖z1.2‖ + ‖z2.2‖ + ‖z3.2‖ := by
    linarith [dist_le_norm_add_norm z2.2 z1.2, norm_nonneg z0.2, norm_nonneg z3.2]
  have hy3 : dist z0.2 z3.2 ≤ ‖z0.2‖ + ‖z1.2‖ + ‖z2.2‖ + ‖z3.2‖ := by
    linarith [dist_le_norm_add_norm z0.2 z3.2, norm_nonneg z1.2, norm_nonneg z2.2]
  have hy4 : dist z2.2 z3.2 ≤ ‖z0.2‖ + ‖z1.2‖ + ‖z2.2‖ + ‖z3.2‖ := by
    linarith [dist_le_norm_add_norm z2.2 z3.2, norm_nonneg z0.2, norm_nonneg z1.2]
  rw [cross4, Real.norm_eq_abs, abs_mul, abs_of_nonneg dist_nonneg]
  have hab : |(dist z0.2 z1.2 - dist z2.2 z1.2) - (dist z0.2 z3.2 - dist z2.2 z3.2)| ≤
      4 * (‖z0.2‖ + ‖z1.2‖ + ‖z2.2‖ + ‖z3.2‖) := by
    rw [abs_le]; constructor <;> linarith [dist_nonneg (x := z0.2) (y := z1.2),
      dist_nonneg (x := z2.2) (y := z1.2), dist_nonneg (x := z0.2) (y := z3.2),
      dist_nonneg (x := z2.2) (y := z3.2)]
  calc dist z0.1 z1.1 * |(dist z0.2 z1.2 - dist z2.2 z1.2) - (dist z0.2 z3.2 - dist z2.2 z3.2)|
      ≤ (‖z0.1‖ + ‖z1.1‖ + ‖z2.1‖ + ‖z3.1‖) * (4 * (‖z0.2‖ + ‖z1.2‖ + ‖z2.2‖ + ‖z3.2‖)) :=
        mul_le_mul hx hab (abs_nonneg _) hX
    _ = 4 * ((‖z0.1‖ + ‖z1.1‖ + ‖z2.1‖ + ‖z3.1‖) * (‖z0.2‖ + ‖z1.2‖ + ‖z2.2‖ + ‖z3.2‖)) := by ring

private lemma fixOne_cross4_eq_zero {p q : ℕ}
    (μ : Measure (Vec p)) (ν : Measure (Vec q))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hν : Integrable (fun y : Vec q => ‖y‖) ν)
    (z : Pairs p q) :
    fixOne μ ν z cross4 = 0 ∧
    fixOne μ ν z (fun x a b c => cross4 a x c b) = 0 ∧
    fixOne μ ν z (fun x a b c => cross4 b a x c) = 0 ∧
    fixOne μ ν z (fun x a b c => cross4 a b c x) = 0 := by
  have hzero_pair : ∀ (c : ℝ) (f : Vec q → ℝ), Integrable f ν →
      (∫ w : Vec q × Vec q, c * (f w.1 - f w.2) ∂ν.prod ν) = 0 := by
    intro c f hf
    rw [integral_const_mul, integral_sub (hf.comp_fst ν) (hf.comp_snd ν),
      integral_prod _ (hf.comp_fst ν), integral_prod _ (hf.comp_snd ν)]
    simp [integral_const]
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold fixOne cross4
    have hi : ∀ a y,
        (∫ w : Vec q × Vec q,
          dist z.1 a * ((dist z.2 w.1 - dist y w.1) - (dist z.2 w.2 - dist y w.2)) ∂ν.prod ν) = 0 :=
      fun a y => hzero_pair (dist z.1 a) (fun u => dist z.2 u - dist y u)
        ((integrable_dist_left hν z.2).sub (integrable_dist_left hν y))
    simp [hi]
  · unfold fixOne cross4
    have hi : ∀ a y,
        (∫ w : Vec q × Vec q,
          dist a z.1 * ((dist w.1 z.2 - dist w.2 z.2) - (dist w.1 y - dist w.2 y)) ∂ν.prod ν) = 0 :=
      fun a y => by
        have h := hzero_pair (dist a z.1) (fun u => dist z.2 u - dist y u)
          ((integrable_dist_left hν z.2).sub (integrable_dist_left hν y))
        convert h using 2; funext w; simp only [dist_comm]; ring
    simp [hi]
  · unfold fixOne cross4
    have hi : ∀ (a b : Vec p) (y : Vec q),
        (∫ w : Vec q × Vec q,
          dist b a * ((dist y w.1 - dist z.2 w.1) - (dist y w.2 - dist z.2 w.2)) ∂ν.prod ν) = 0 :=
      fun a b y => hzero_pair (dist b a) (fun u => dist y u - dist z.2 u)
        ((integrable_dist_left hν y).sub (integrable_dist_left hν z.2))
    simp [hi]
  · unfold fixOne cross4
    have hi : ∀ (a b : Vec p) (y : Vec q),
        (∫ w : Vec q × Vec q,
          dist a b * ((dist w.1 y - dist w.2 y) - (dist w.1 z.2 - dist w.2 z.2)) ∂ν.prod ν) = 0 :=
      fun a b y => by
        have h := hzero_pair (dist a b) (fun u => dist y u - dist z.2 u)
          ((integrable_dist_left hν y).sub (integrable_dist_left hν z.2))
        convert h using 2; funext w; simp only [dist_comm]; ring
    simp [hi]

private lemma sum_perm_rawKernel_eq_cross4 {p q : ℕ}
    (v : Fin 4 → Vec p × Vec q) :
    (∑ σ : Equiv.Perm (Fin 4),
      (dist (v (σ 0)).1 (v (σ 1)).1 * dist (v (σ 0)).2 (v (σ 1)).2 +
       dist (v (σ 0)).1 (v (σ 1)).1 * dist (v (σ 2)).2 (v (σ 3)).2 -
       2 * (dist (v (σ 0)).1 (v (σ 1)).1 * dist (v (σ 0)).2 (v (σ 2)).2))) =
    (∑ σ : Equiv.Perm (Fin 4),
      cross4 (v (σ 0)) (v (σ 1)) (v (σ 2)) (v (σ 3))) := by
  have hswap12 :
      (∑ σ : Equiv.Perm (Fin 4),
        dist (v (σ 0)).1 (v (σ 1)).1 * dist (v (σ 2)).2 (v (σ 1)).2) =
      (∑ σ : Equiv.Perm (Fin 4),
        dist (v (σ 0)).1 (v (σ 1)).1 * dist (v (σ 0)).2 (v (σ 2)).2) := by
    refine Fintype.sum_equiv (Equiv.mulRight (Equiv.swap (0 : Fin 4) 1)) _ _ fun σ => ?_
    have h2 : (Equiv.swap (0 : Fin 4) 1) 2 = 2 := by decide
    simp only [Equiv.coe_mulRight, Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_right, h2]
    rw [dist_comm (v (σ 0)).1 (v (σ 1)).1, dist_comm (v (σ 2)).2 (v (σ 1)).2]
  have hswap23 :
      (∑ σ : Equiv.Perm (Fin 4),
        dist (v (σ 0)).1 (v (σ 1)).1 * dist (v (σ 0)).2 (v (σ 3)).2) =
      (∑ σ : Equiv.Perm (Fin 4),
        dist (v (σ 0)).1 (v (σ 1)).1 * dist (v (σ 0)).2 (v (σ 2)).2) := by
    refine Fintype.sum_equiv (Equiv.mulRight (Equiv.swap (2 : Fin 4) 3)) _ _ fun σ => ?_
    have h0 : (Equiv.swap (2 : Fin 4) 3) 0 = 0 := by decide
    have h1 : (Equiv.swap (2 : Fin 4) 3) 1 = 1 := by decide
    simp only [Equiv.coe_mulRight, Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_right, h0, h1]
  simp only [cross4, mul_sub, mul_add]
  simp only [sum_sub_distrib, sum_add_distrib]
  have h2m : (∑ σ : Equiv.Perm (Fin 4),
      2 * (dist (v (σ 0)).1 (v (σ 1)).1 * dist (v (σ 0)).2 (v (σ 2)).2)) =
      2 * ∑ σ : Equiv.Perm (Fin 4),
      dist (v (σ 0)).1 (v (σ 1)).1 * dist (v (σ 0)).2 (v (σ 2)).2 := by
    simp only [← mul_sum]
  rw [h2m, hswap12, hswap23]; ring

private lemma mp_swap12 {α : Type*} [MeasurableSpace α] (π : Measure α) [SigmaFinite π] :
    MeasurePreserving (fun t : (α × α) × α => ((t.1.2, t.1.1), t.2))
      ((π.prod π).prod π) ((π.prod π).prod π) :=
  (Measure.measurePreserving_swap (μ := π) (ν := π)).prod (MeasurePreserving.id π)

private lemma mp_swap23 {α : Type*} [MeasurableSpace α] (π : Measure α) [SigmaFinite π] :
    MeasurePreserving (fun t : (α × α) × α => ((t.1.1, t.2), t.1.2))
      ((π.prod π).prod π) ((π.prod π).prod π) := by
  have h1 := measurePreserving_prodAssoc π π π
  have h2 := (MeasurePreserving.id π).prod (Measure.measurePreserving_swap (μ := π) (ν := π))
  have h3 := (measurePreserving_prodAssoc π π π).symm MeasurableEquiv.prodAssoc
  have hc := (h3.comp h2).comp h1
  convert hc using 1; rfl

private lemma mp_mid {α β γ δ : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSpace δ]
    (μα : Measure α) (μβ : Measure β) (μγ : Measure γ) (μδ : Measure δ)
    [SigmaFinite μα] [SigmaFinite μβ] [SigmaFinite μγ] [SigmaFinite μδ] :
    MeasurePreserving (fun p : (α × β) × (γ × δ) => ((p.1.1, p.2.1), (p.1.2, p.2.2)))
      ((μα.prod μβ).prod (μγ.prod μδ)) ((μα.prod μγ).prod (μβ.prod μδ)) := by
  have h1 := measurePreserving_prodAssoc μα μβ (μγ.prod μδ)
  have h2 := (MeasurePreserving.id μα).prod
    ((measurePreserving_prodAssoc μβ μγ μδ).symm MeasurableEquiv.prodAssoc)
  have h3 := (MeasurePreserving.id μα).prod
    ((Measure.measurePreserving_swap (μ := μβ) (ν := μγ)).prod (MeasurePreserving.id μδ))
  have h4 := (MeasurePreserving.id μα).prod
    (measurePreserving_prodAssoc μγ μβ μδ)
  have h5 := (measurePreserving_prodAssoc μα μγ (μβ.prod μδ)).symm MeasurableEquiv.prodAssoc
  have hc := h5.comp (h4.comp (h3.comp (h2.comp h1)))
  convert hc using 1; rfl

private lemma int_prod3_eq_fixOne {p q : ℕ}
    (μ : Measure (Vec p)) (ν : Measure (Vec q))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (K : Pairs p q → Pairs p q → Pairs p q → ℝ)
    (hI : Integrable (fun t : (Pairs p q × Pairs p q) × Pairs p q =>
      K t.1.1 t.1.2 t.2) (((μ.prod ν).prod (μ.prod ν)).prod (μ.prod ν))) :
    (∫ t, K t.1.1 t.1.2 t.2 ∂(((μ.prod ν).prod (μ.prod ν)).prod (μ.prod ν))) =
      ∫ a, ∫ b, ∫ c, ∫ y, ∫ w, K (a, w.1) (b, y) (c, w.2) ∂ν.prod ν ∂ν ∂μ ∂μ ∂μ := by
  let S := (((μ.prod μ).prod μ).prod ν).prod (ν.prod ν)
  let P := ((μ.prod ν).prod (μ.prod ν)).prod (μ.prod ν)
  let φ : (((Vec p × Vec p) × Vec p) × Vec q) ×
      (Vec q × Vec q) ≃ᵐ
      ((Vec p × Vec q) × (Vec p × Vec q)) ×
      (Vec p × Vec q) :=
    { toFun := fun s => (((s.1.1.1.1, s.2.1), (s.1.1.1.2, s.1.2)), (s.1.1.2, s.2.2))
      invFun := fun t => ((((t.1.1.1, t.1.2.1), t.2.1), t.1.2.2), (t.1.1.2, t.2.2))
      left_inv := fun s => by rcases s with ⟨⟨⟨⟨a, b⟩, c⟩, y⟩, ⟨w1, w2⟩⟩; rfl
      right_inv := fun t => by rcases t with ⟨⟨⟨a, w1⟩, ⟨b, y⟩⟩, ⟨c, w2⟩⟩; rfl
      measurable_toFun := by measurability
      measurable_invFun := by measurability }
  have hs1 := measurePreserving_prodAssoc ((μ.prod μ).prod μ) ν (ν.prod ν)
  have hs2 := (MeasurePreserving.id ((μ.prod μ).prod μ)).prod
    ((measurePreserving_prodAssoc ν ν ν).symm MeasurableEquiv.prodAssoc)
  have hs3 := (MeasurePreserving.id ((μ.prod μ).prod μ)).prod
    ((Measure.measurePreserving_swap (μ := ν) (ν := ν)).prod (MeasurePreserving.id ν))
  have hs4 := mp_mid (μ.prod μ) μ (ν.prod ν) ν
  have hs5 := (mp_mid μ μ ν ν).prod (MeasurePreserving.id (μ.prod ν))
  have hmp : MeasurePreserving φ S P := by
    have hc := hs5.comp (hs4.comp (hs3.comp (hs2.comp hs1)))
    convert hc using 1
    funext s; rcases s with ⟨⟨⟨⟨a, b⟩, c⟩, y⟩, ⟨w1, w2⟩⟩; rfl
  have heq : (∫ t, K t.1.1 t.1.2 t.2 ∂P) = ∫ s, K (φ s).1.1 (φ s).1.2 (φ s).2 ∂S :=
    (hmp.integral_comp φ.measurableEmbedding (fun t => K t.1.1 t.1.2 t.2)).symm
  rw [heq]
  have hIS : Integrable (fun s => K (φ s).1.1 (φ s).1.2 (φ s).2) S :=
    hmp.integrable_comp_of_integrable hI
  rw [integral_prod _ hIS, integral_prod _ hIS.integral_prod_left,
    integral_prod _ hIS.integral_prod_left.integral_prod_left,
    integral_prod _ hIS.integral_prod_left.integral_prod_left.integral_prod_left]
  rfl

private lemma int_perm_cross4_eq_zero {p q : ℕ}
    (μ : Measure (Vec p)) (ν : Measure (Vec q))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : Integrable (fun x : Vec p => ‖x‖) μ)
    (hν : Integrable (fun y : Vec q => ‖y‖) ν)
    (z : Pairs p q)
    (hfix :
      fixOne μ ν z cross4 = 0 ∧
      fixOne μ ν z (fun x a b c => cross4 a x c b) = 0 ∧
      fixOne μ ν z (fun x a b c => cross4 b a x c) = 0 ∧
      fixOne μ ν z (fun x a b c => cross4 a b c x) = 0)
    (σ : Equiv.Perm (Fin 4)) :
    (∫ t,
      cross4
        ((![z, t.1.1, t.1.2, t.2] : Fin 4 → Pairs p q) (σ 0))
        ((![z, t.1.1, t.1.2, t.2] : Fin 4 → Pairs p q) (σ 1))
        ((![z, t.1.1, t.1.2, t.2] : Fin 4 → Pairs p q) (σ 2))
        ((![z, t.1.1, t.1.2, t.2] : Fin 4 → Pairs p q) (σ 3))
      ∂(((μ.prod ν).prod (μ.prod ν)).prod (μ.prod ν))) = 0 := by
  let π := μ.prod ν
  let P := (π.prod π).prod π
  let e12 : ((Pairs p q × Pairs p q) × Pairs p q) ≃ᵐ ((Pairs p q × Pairs p q) × Pairs p q) :=
    MeasurableEquiv.prodComm.prodCongr (MeasurableEquiv.refl _)
  let e23 : ((Pairs p q × Pairs p q) × Pairs p q) ≃ᵐ ((Pairs p q × Pairs p q) × Pairs p q) :=
    (MeasurableEquiv.prodAssoc.trans ((MeasurableEquiv.refl _).prodCongr MeasurableEquiv.prodComm)).trans
      MeasurableEquiv.prodAssoc.symm
  let e123 := e12.trans e23
  let e132 := e23.trans e12
  let e13 := (e12.trans e23).trans e12
  have h12 : MeasurePreserving e12 P P := mp_swap12 π
  have h23 : MeasurePreserving e23 P P := mp_swap23 π
  have h123 : MeasurePreserving e123 P P := h23.comp h12
  have h132 : MeasurePreserving e132 P P := h12.comp h23
  have h13 : MeasurePreserving e13 P P := (h12.comp h23).comp h12
  have hcont_c4 : ∀ (f0 f1 f2 f3 : (Pairs p q × Pairs p q) × Pairs p q → Pairs p q),
      Continuous f0 → Continuous f1 → Continuous f2 → Continuous f3 →
      Continuous (fun x => cross4 (f0 x) (f1 x) (f2 x) (f3 x)) :=
    fun _ _ _ _ h0 h1 h2 h3 =>
      (h0.fst.dist h1.fst).mul (((h0.snd.dist h1.snd).sub (h2.snd.dist h1.snd)).sub
        ((h0.snd.dist h3.snd).sub (h2.snd.dist h3.snd)))
  have hI0 : Integrable (fun t : (Pairs p q × Pairs p q) × Pairs p q =>
      cross4 z t.1.1 t.1.2 t.2) P :=
    ((integrable_dom hμ hν z.1 z.2).const_mul 4).mono'
      (hcont_c4 (fun _ => z) (fun t => t.1.1) (fun t => t.1.2) (fun t => t.2)
        continuous_const (continuous_fst.comp continuous_fst)
        (continuous_snd.comp continuous_fst) continuous_snd).aestronglyMeasurable
      (Filter.Eventually.of_forall fun t => cross4_le_dom z t.1.1 t.1.2 t.2)
  have hI1 : Integrable (fun t : (Pairs p q × Pairs p q) × Pairs p q =>
      cross4 t.1.1 z t.2 t.1.2) P :=
    ((integrable_dom hμ hν z.1 z.2).const_mul 4).mono'
      (hcont_c4 (fun t => t.1.1) (fun _ => z) (fun t => t.2) (fun t => t.1.2)
        (continuous_fst.comp continuous_fst) continuous_const
        continuous_snd (continuous_snd.comp continuous_fst)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun t => (cross4_le_dom t.1.1 z t.2 t.1.2).trans_eq (by ring))
  have hI2 : Integrable (fun t : (Pairs p q × Pairs p q) × Pairs p q =>
      cross4 t.1.2 t.1.1 z t.2) P :=
    ((integrable_dom hμ hν z.1 z.2).const_mul 4).mono'
      (hcont_c4 (fun t => t.1.2) (fun t => t.1.1) (fun _ => z) (fun t => t.2)
        (continuous_snd.comp continuous_fst) (continuous_fst.comp continuous_fst)
        continuous_const continuous_snd).aestronglyMeasurable
      (Filter.Eventually.of_forall fun t => (cross4_le_dom t.1.2 t.1.1 z t.2).trans_eq (by ring))
  have hI3 : Integrable (fun t : (Pairs p q × Pairs p q) × Pairs p q =>
      cross4 t.1.1 t.1.2 t.2 z) P :=
    ((integrable_dom hμ hν z.1 z.2).const_mul 4).mono'
      (hcont_c4 (fun t => t.1.1) (fun t => t.1.2) (fun t => t.2) (fun _ => z)
        (continuous_fst.comp continuous_fst) (continuous_snd.comp continuous_fst)
        continuous_snd continuous_const).aestronglyMeasurable
      (Filter.Eventually.of_forall fun t => (cross4_le_dom t.1.1 t.1.2 t.2 z).trans_eq (by ring))
  have hz0 : (∫ t, cross4 z t.1.1 t.1.2 t.2 ∂P) = 0 :=
    (int_prod3_eq_fixOne μ ν (cross4 z) hI0).trans hfix.1
  have hz1 : (∫ t, cross4 t.1.1 z t.2 t.1.2 ∂P) = 0 :=
    (int_prod3_eq_fixOne μ ν (fun a b c => cross4 a z c b) hI1).trans hfix.2.1
  have hz2 : (∫ t, cross4 t.1.2 t.1.1 z t.2 ∂P) = 0 :=
    (int_prod3_eq_fixOne μ ν (fun a b c => cross4 b a z c) hI2).trans hfix.2.2.1
  have hz3 : (∫ t, cross4 t.1.1 t.1.2 t.2 z ∂P) = 0 :=
    (int_prod3_eq_fixOne μ ν (fun a b c => cross4 a b c z) hI3).trans hfix.2.2.2
  have hperm_eq : ∀ (F : Pairs p q → Pairs p q → Pairs p q → ℝ),
      (∫ t, F t.1.1 t.1.2 t.2 ∂P) = 0 →
      ∀ (a b c : Fin 4), a ≠ 0 → b ≠ 0 → c ≠ 0 → a ≠ b → a ≠ c → b ≠ c →
      (∫ t, F ((![z, t.1.1, t.1.2, t.2] : Fin 4 → _) a)
              ((![z, t.1.1, t.1.2, t.2] : Fin 4 → _) b)
              ((![z, t.1.1, t.1.2, t.2] : Fin 4 → _) c) ∂P) = 0 := by
    intro F hF a b c ha hb hc hab hac hbc
    let G := fun t : (Pairs p q × Pairs p q) × Pairs p q => F t.1.1 t.1.2 t.2
    fin_cases a <;> fin_cases b <;> fin_cases c <;> try contradiction
    · simpa [G] using hF
    · exact (h23.integral_comp e23.measurableEmbedding G).trans hF
    · exact (h12.integral_comp e12.measurableEmbedding G).trans hF
    · exact (h123.integral_comp e123.measurableEmbedding G).trans hF
    · exact (h132.integral_comp e132.measurableEmbedding G).trans hF
    · exact (h13.integral_comp e13.measurableEmbedding G).trans hF
  have h01 : σ 0 ≠ σ 1 := fun h => by have := σ.injective h; omega
  have h02 : σ 0 ≠ σ 2 := fun h => by have := σ.injective h; omega
  have h03 : σ 0 ≠ σ 3 := fun h => by have := σ.injective h; omega
  have h12' : σ 1 ≠ σ 2 := fun h => by have := σ.injective h; omega
  have h13' : σ 1 ≠ σ 3 := fun h => by have := σ.injective h; omega
  have h23' : σ 2 ≠ σ 3 := fun h => by have := σ.injective h; omega
  by_cases k0 : σ 0 = 0
  · simp only [k0, Matrix.cons_val_zero]
    exact hperm_eq (fun a b c => cross4 z a b c) hz0 (σ 1) (σ 2) (σ 3)
      (k0 ▸ h01.symm) (k0 ▸ h02.symm) (k0 ▸ h03.symm) h12' h13' h23'
  · by_cases k1 : σ 1 = 0
    · simp only [k1, Matrix.cons_val_zero]
      exact hperm_eq (fun a b c => cross4 a z c b) hz1 (σ 0) (σ 3) (σ 2)
        k0 (k1 ▸ h13'.symm) (k1 ▸ h12'.symm) h03 h02 h23'.symm
    · by_cases k2 : σ 2 = 0
      · simp only [k2, Matrix.cons_val_zero]
        exact hperm_eq (fun a b c => cross4 b a z c) hz2 (σ 1) (σ 0) (σ 3)
          k1 k0 (k2 ▸ h23'.symm) h01.symm h13' h03
      · have k3 : σ 3 = 0 := by
          have := σ.surjective 0
          rcases this with ⟨i, hi⟩
          fin_cases i
          · exact (k0 hi).elim
          · exact (k1 hi).elim
          · exact (k2 hi).elim
          · exact hi
        simp only [k3, Matrix.cons_val_zero]
        exact hperm_eq (fun a b c => cross4 a b c z) hz3 (σ 0) (σ 1) (σ 2)
          k0 k1 k2 h01 h02 h12'

theorem solution : Audit.A10234.claim_35 ↔ Audit.A10234s35.claim_1 := by
  constructor
  · intro h p q hp hq Ω _ P _ X Y hXm hYm hX1 hY1 hX2 hY2 hInd
    let e := EuclideanSpace.equiv (Fin p) ℝ
    let f := EuclideanSpace.equiv (Fin q) ℝ
    let μ : Measure (Vec p) := (P.map X).map e.symm
    let ν : Measure (Vec q) := (P.map Y).map f.symm
    haveI : IsProbabilityMeasure (P.map X) := ⟨by rw [Measure.map_apply hXm MeasurableSet.univ]; simp⟩
    haveI : IsProbabilityMeasure (P.map Y) := ⟨by rw [Measure.map_apply hYm MeasurableSet.univ]; simp⟩
    haveI : IsProbabilityMeasure μ := ⟨by rw [Measure.map_apply e.symm.continuous.measurable MeasurableSet.univ]; simp⟩
    haveI : IsProbabilityMeasure ν := ⟨by rw [Measure.map_apply f.symm.continuous.measurable MeasurableSet.univ]; simp⟩
    have hμ1 : Integrable (fun x : Vec p => ‖x‖) μ := by
      rw [integrable_map_measure continuous_norm.aestronglyMeasurable e.symm.continuous.measurable.aemeasurable]
      exact hX1.congr (Filter.Eventually.of_forall fun x => eNorm_eq_norm x)
    have hν1 : Integrable (fun y : Vec q => ‖y‖) ν := by
      rw [integrable_map_measure continuous_norm.aestronglyMeasurable f.symm.continuous.measurable.aemeasurable]
      exact hY1.congr (Filter.Eventually.of_forall fun y => eNorm_eq_norm y)
    have hμ2 : MemLp id 2 μ := memLp_two_of_integrable_sq (by
      have hm : AEStronglyMeasurable (fun x : Vec p => ‖x‖ ^ 2) μ :=
        (Continuous.pow continuous_norm 2).aestronglyMeasurable
      have h := (integrable_map_measure hm e.symm.continuous.measurable.aemeasurable).mpr
        (hX2.congr (Filter.Eventually.of_forall fun x => by dsimp [Function.comp_def]; rw [eNorm_eq_norm]))
      exact h)
    have hν2 : MemLp id 2 ν := memLp_two_of_integrable_sq (by
      have hm : AEStronglyMeasurable (fun y : Vec q => ‖y‖ ^ 2) ν :=
        (Continuous.pow continuous_norm 2).aestronglyMeasurable
      have h := (integrable_map_measure hm f.symm.continuous.measurable.aemeasurable).mpr
        (hY2.congr (Filter.Eventually.of_forall fun y => by dsimp [Function.comp_def]; rw [eNorm_eq_norm]))
      exact h)
    refine ⟨?_, fun n hn Xs Ys => ?_⟩
    · intro z
      let z0 : Pairs p q := (e.symm z.1, f.symm z.2)
      have hfix := (h p q hp hq).2 μ ν inferInstance inferInstance hμ2 hν2 z0
      let π := μ.prod ν
      let P3 := (π.prod π).prod π
      have hmap : π.map (Prod.map e f) = (P.map X).prod (P.map Y) := by
        rw [← Measure.map_prod_map μ ν e.continuous.measurable f.continuous.measurable,
          Measure.map_map e.continuous.measurable e.symm.continuous.measurable,
          Measure.map_map f.continuous.measurable f.symm.continuous.measurable]
        simp [Function.comp_def]
      have hsym_eq : ∀ t : (Pairs p q × Pairs p q) × Pairs p q,
          symKernel p q ![z, (e t.1.1.1, f t.1.1.2), (e t.1.2.1, f t.1.2.2), (e t.2.1, f t.2.2)] =
          (∑ σ : Equiv.Perm (Fin 4),
            cross4
              ((![z0, t.1.1, t.1.2, t.2] : Fin 4 → Pairs p q) (σ 0))
              ((![z0, t.1.1, t.1.2, t.2] : Fin 4 → Pairs p q) (σ 1))
              ((![z0, t.1.1, t.1.2, t.2] : Fin 4 → Pairs p q) (σ 2))
              ((![z0, t.1.1, t.1.2, t.2] : Fin 4 → Pairs p q) (σ 3))) / 24 := by
        intro t
        unfold symKernel rawKernel
        simp only [eDist_eq_dist]
        let v0 : Fin 4 → Pairs p q := ![z0, t.1.1, t.1.2, t.2]
        have hv : ∀ i : Fin 4,
            ((e.symm ((![z, (e t.1.1.1, f t.1.1.2), (e t.1.2.1, f t.1.2.2), (e t.2.1, f t.2.2)] : Fin 4 → _) i).1),
             (f.symm ((![z, (e t.1.1.1, f t.1.1.2), (e t.1.2.1, f t.1.2.2), (e t.2.1, f t.2.2)] : Fin 4 → _) i).2)) =
            v0 i := fun i => by fin_cases i <;> simp [v0, z0]
        congr 1
        refine (sum_congr rfl fun σ _ => ?_).trans (sum_perm_rawKernel_eq_cross4 v0)
        have h1 : ∀ i : Fin 4, e.symm ((![z, (e t.1.1.1, f t.1.1.2), (e t.1.2.1, f t.1.2.2), (e t.2.1, f t.2.2)] : Fin 4 → _) i).1 = (v0 i).1 :=
          fun i => congrArg Prod.fst (hv i)
        have h2 : ∀ i : Fin 4, f.symm ((![z, (e t.1.1.1, f t.1.1.2), (e t.1.2.1, f t.1.2.2), (e t.2.1, f t.2.2)] : Fin 4 → _) i).2 = (v0 i).2 :=
          fun i => congrArg Prod.snd (hv i)
        rw [h1 (σ 0), h1 (σ 1), h2 (σ 0), h2 (σ 1), h2 (σ 2), h2 (σ 3)]
      have hsum_eq :
          (∫ t, symKernel p q ![z, (e t.1.1.1, f t.1.1.2), (e t.1.2.1, f t.1.2.2), (e t.2.1, f t.2.2)] ∂P3) =
          (∫ t, (∑ σ : Equiv.Perm (Fin 4),
            cross4
              ((![z0, t.1.1, t.1.2, t.2] : Fin 4 → Pairs p q) (σ 0))
              ((![z0, t.1.1, t.1.2, t.2] : Fin 4 → Pairs p q) (σ 1))
              ((![z0, t.1.1, t.1.2, t.2] : Fin 4 → Pairs p q) (σ 2))
              ((![z0, t.1.1, t.1.2, t.2] : Fin 4 → Pairs p q) (σ 3))) / 24 ∂P3) :=
        congrArg _ (funext hsym_eq)
      have hInt_sum : ∀ σ : Equiv.Perm (Fin 4),
          Integrable (fun t : (Pairs p q × Pairs p q) × Pairs p q =>
            cross4
              ((![z0, t.1.1, t.1.2, t.2] : Fin 4 → Pairs p q) (σ 0))
              ((![z0, t.1.1, t.1.2, t.2] : Fin 4 → Pairs p q) (σ 1))
              ((![z0, t.1.1, t.1.2, t.2] : Fin 4 → Pairs p q) (σ 2))
              ((![z0, t.1.1, t.1.2, t.2] : Fin 4 → Pairs p q) (σ 3))) P3 := by
        intro σ
        refine ((integrable_dom hμ1 hν1 z0.1 z0.2).const_mul 4).mono' ?_ (Filter.Eventually.of_forall fun t => ?_)
        · have hc : ∀ i : Fin 4, Continuous (fun t : (Pairs p q × Pairs p q) × Pairs p q =>
              (![z0, t.1.1, t.1.2, t.2] : Fin 4 → _) i) := fun i => by fin_cases i <;> fun_prop
          exact ((hc (σ 0)).fst.dist (hc (σ 1)).fst |>.mul
            (((hc (σ 0)).snd.dist (hc (σ 1)).snd |>.sub ((hc (σ 2)).snd.dist (hc (σ 1)).snd)).sub
             ((hc (σ 0)).snd.dist (hc (σ 3)).snd |>.sub ((hc (σ 2)).snd.dist (hc (σ 3)).snd)))).aestronglyMeasurable
        · let v : Fin 4 → Pairs p q := ![z0, t.1.1, t.1.2, t.2]
          refine (cross4_le_dom (v (σ 0)) (v (σ 1)) (v (σ 2)) (v (σ 3))).trans_eq ?_
          have hx : ∑ i : Fin 4, ‖(v (σ i)).1‖ = ∑ i : Fin 4, ‖(v i).1‖ :=
            Fintype.sum_equiv σ _ _ fun _ => rfl
          have hy : ∑ i : Fin 4, ‖(v (σ i)).2‖ = ∑ i : Fin 4, ‖(v i).2‖ :=
            Fintype.sum_equiv σ _ _ fun _ => rfl
          have hxf : ‖(v (σ 0)).1‖ + ‖(v (σ 1)).1‖ + ‖(v (σ 2)).1‖ + ‖(v (σ 3)).1‖ =
              ‖z0.1‖ + ‖t.1.1.1‖ + ‖t.1.2.1‖ + ‖t.2.1‖ := by
            simpa [Fin.sum_univ_four, v, add_assoc] using hx
          have hyf : ‖(v (σ 0)).2‖ + ‖(v (σ 1)).2‖ + ‖(v (σ 2)).2‖ + ‖(v (σ 3)).2‖ =
              ‖z0.2‖ + ‖t.1.1.2‖ + ‖t.1.2.2‖ + ‖t.2.2‖ := by
            simpa [Fin.sum_univ_four, v, add_assoc] using hy
          rw [hxf, hyf]
      have hInt_sym : Integrable (fun t : (Pairs p q × Pairs p q) × Pairs p q =>
          symKernel p q ![z, (e t.1.1.1, f t.1.1.2), (e t.1.2.1, f t.1.2.2), (e t.2.1, f t.2.2)]) P3 :=
        ((integrable_finsetSum _ fun σ _ => hInt_sum σ).div_const 24).congr (Filter.Eventually.of_forall fun t => (hsym_eq t).symm)
      have hrhs_zero : (∫ t, (∑ σ : Equiv.Perm (Fin 4),
          cross4
            ((![z0, t.1.1, t.1.2, t.2] : Fin 4 → Pairs p q) (σ 0))
            ((![z0, t.1.1, t.1.2, t.2] : Fin 4 → Pairs p q) (σ 1))
            ((![z0, t.1.1, t.1.2, t.2] : Fin 4 → Pairs p q) (σ 2))
            ((![z0, t.1.1, t.1.2, t.2] : Fin 4 → Pairs p q) (σ 3))) / 24 ∂P3) = 0 := by
        rw [integral_div, integral_finsetSum _ fun σ _ => hInt_sum σ]
        exact div_eq_zero_iff.mpr (Or.inl (sum_eq_zero fun σ _ =>
          int_perm_cross4_eq_zero μ ν hμ1 hν1 z0 hfix σ))
      have hlhs_eq :
          (∫ z1, ∫ z2, ∫ z3, symKernel p q ![z, z1, z2, z3] ∂((P.map X).prod (P.map Y)) ∂((P.map X).prod (P.map Y)) ∂((P.map X).prod (P.map Y))) =
          (∫ t, symKernel p q ![z, (e t.1.1.1, f t.1.1.2), (e t.1.2.1, f t.1.2.2), (e t.2.1, f t.2.2)] ∂P3) := by
        let ef : Pairs p q ≃ᵐ (EuclidVec p × EuclidVec q) :=
          (e.toHomeomorph.prodCongr f.toHomeomorph).toMeasurableEquiv
        have hmp_ef : MeasurePreserving ef π ((P.map X).prod (P.map Y)) :=
          ⟨ef.measurable, hmap⟩
        have hstep : (∫ z1, ∫ z2, ∫ z3, symKernel p q ![z, z1, z2, z3]
            ∂((P.map X).prod (P.map Y)) ∂((P.map X).prod (P.map Y)) ∂((P.map X).prod (P.map Y))) =
          ∫ t1, ∫ t2, ∫ t3, symKernel p q ![z, (e t1.1, f t1.2), (e t2.1, f t2.2), (e t3.1, f t3.2)] ∂π ∂π ∂π := by
          refine (hmp_ef.integral_comp ef.measurableEmbedding
            (fun z1 => ∫ z2, ∫ z3, symKernel p q ![z, z1, z2, z3] ∂((P.map X).prod (P.map Y)) ∂((P.map X).prod (P.map Y)))).symm.trans ?_
          refine integral_congr_ae (Filter.Eventually.of_forall fun t1 => ?_)
          refine (hmp_ef.integral_comp ef.measurableEmbedding
            (fun z2 => ∫ z3, symKernel p q ![z, ef t1, z2, z3] ∂((P.map X).prod (P.map Y)))).symm.trans ?_
          refine integral_congr_ae (Filter.Eventually.of_forall fun t2 => ?_)
          exact (hmp_ef.integral_comp ef.measurableEmbedding
            (fun z3 => symKernel p q ![z, ef t1, ef t2, z3])).symm
        rw [hstep, ← integral_prod _ hInt_sym.integral_prod_left, ← integral_prod _ hInt_sym]
      exact hlhs_eq.trans (hsum_eq.trans hrhs_zero)
    · rw [rawKernel_sum_eq_avg_cross4 hn Xs Ys]
      rw [← (h p q hp hq).1 n hn (fun i => (e.symm (Xs i), f.symm (Ys i)))]
      exact emp_eq_vnSq Xs Ys
  · intro h p q hp hq
    have h0 := h p q hp hq PUnit (Measure.dirac ()) (fun _ => 0) (fun _ => 0)
      measurable_const measurable_const
      (by simp only [Measure.map_const, measure_univ, one_smul]; exact integrable_dirac (by simp))
      (by simp only [Measure.map_const, measure_univ, one_smul]; exact integrable_dirac (by simp))
      (by simp only [Measure.map_const, measure_univ, one_smul]; exact integrable_dirac (by simp))
      (by simp only [Measure.map_const, measure_univ, one_smul]; exact integrable_dirac (by simp))
      (by simp [Measure.map_const, Measure.dirac_prod_dirac])
    refine ⟨fun n hn Z => ?_, fun μ ν _ _ hμ2 hν2 z => ?_⟩
    · let e := EuclideanSpace.equiv (Fin p) ℝ
      let f := EuclideanSpace.equiv (Fin q) ℝ
      have hZ := h0.2 n hn (fun i => e (Z i).1) (fun i => f (Z i).2)
      have heq := rawKernel_sum_eq_avg_cross4 hn (fun i => e (Z i).1) (fun i => f (Z i).2)
      have hemp := emp_eq_vnSq (fun i => e (Z i).1) (fun i => f (Z i).2)
      simpa [e, f] using hemp.trans (hZ.symm.trans heq)
    · exact fixOne_cross4_eq_zero μ ν (integrable_norm_of_memLp_two hν2) z

end Sub.S10234s35
