import Audit.A10265
import Audit.A10265s36
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Independence.Integration
import Mathlib.Analysis.Matrix.MeasurableSpace
import Mathlib.Tactic.Positivity

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S11259

open Audit.A10265 Audit.A10265s36 Matrix MeasureTheory ProbabilityTheory
open scoped Matrix ENNReal NNReal
variable {n : ℕ}

abbrev Ix36 (n : ℕ) := Fin n × Fin n
abbrev Ω36 (n : ℕ) := Ix36 n → ℝ
noncomputable def var36 (n : ℕ) : ℝ≥0 := Real.toNNReal ((1 / Real.sqrt (n:ℝ))^2)
noncomputable def ν36 (n : ℕ) : Measure ℝ := gaussianReal 0 (var36 n)
noncomputable def law36 (n : ℕ) : expected n := (gaussianMatrixMeasure n).map toSquareMatrix

theorem m36 : Measurable (toSquareMatrix (N:=n)) :=
  Matrix.measurable_iff.mpr fun i j => measurable_pi_apply (i,j)

theorem coord36 (z : Ix36 n) :
    MeasurePreserving (fun w : Ω36 n => w z) (gaussianMatrixMeasure n) (ν36 n) :=
  measurePreserving_eval (fun _ : Ix36 n => gaussianReal 0 (var36 n)) z

theorem square36 (z : Ix36 n) :
    MemLp (fun w => w z) 2 (gaussianMatrixMeasure n) :=
  (memLp_id_gaussianReal' 2 (by norm_num)).comp_measurePreserving (coord36 z)

theorem moment36 (z : Ix36 n) : (∫ w, w z ∂gaussianMatrixMeasure n) = 0 := by
  have h := coord36 z
  have e := integral_map (μ:=gaussianMatrixMeasure n) h.measurable.aemeasurable
    (show AEStronglyMeasurable (fun x : ℝ => x) _ from measurable_id.aestronglyMeasurable)
  rw [h.map_eq] at e
  exact e.symm.trans integral_id_gaussianReal

theorem diag36 (z : Ix36 n) : (∫ w, w z * w z ∂gaussianMatrixMeasure n) = 1 / (n:ℝ) := by
  have h := coord36 z
  have e := integral_map (μ:=gaussianMatrixMeasure n) h.measurable.aemeasurable
    (show AEStronglyMeasurable (fun x : ℝ => x^2) _ from (measurable_id.pow_const _).aestronglyMeasurable)
  rw [h.map_eq] at e
  have v := variance_fun_id_gaussianReal (μ:=0) (v:=var36 n)
  rw [variance_eq_integral (X:= fun x : ℝ => x) measurable_id.aemeasurable,integral_id_gaussianReal] at v
  simp only [sub_zero] at v
  simp_rw [← sq]
  rw [← e]
  refine v.trans ?_
  rw [var36,Real.coe_toNNReal _ (sq_nonneg _), div_pow,one_pow,Real.sq_sqrt (Nat.cast_nonneg _)]

theorem mixed36 (z y : Ix36 n) (hne : z ≠ y) :
    (∫ w, w z * w y ∂gaussianMatrixMeasure n) = 0 := by
  have h : iIndepFun (fun i (w : Ω36 n) => w i) (gaussianMatrixMeasure n) :=
    iIndepFun_pi (μ:=fun _ : Ix36 n => gaussianReal 0 (var36 n)) (X:=fun _ => id)
      (fun _ => measurable_id.aemeasurable)
  have e := (h.indepFun hne).integral_mul_eq_mul_integral
    (measurable_pi_apply z).aestronglyMeasurable (measurable_pi_apply y).aestronglyMeasurable
  simpa only [Pi.mul_apply,moment36,zero_mul] using e

theorem iso36 (n : ℕ) : isotropic (law36 n) := by
  constructor
  · constructor
    rw [law36,Measure.map_apply m36 MeasurableSet.univ, Set.preimage_univ]
    unfold gaussianMatrixMeasure
    exact measure_univ
  intro i j k
  have hm : Measurable (fun W : Design n n => W i j * W i k) :=
    Matrix.measurable_apply.mul Matrix.measurable_apply
  unfold law36
  rw [integrable_map_measure hm.aestronglyMeasurable m36.aemeasurable,
    integral_map m36.aemeasurable hm.aestronglyMeasurable]
  refine ⟨(square36 (i,j)).integrable_mul (square36 (i,k)),?_⟩
  by_cases h : j = k
  · subst k
    simp only [ite_true]
    exact diag36 (i,j)
  · rw [ite_eq_right h]
    exact mixed36 (i,j) (i,k) (by simp [h])

theorem expand36 {E : expected n} (h : isotropic E) (x : Col n) :
    (∫ W, mag (W *ᵥ x) ∂E) =
      ∑ i : Fin n, ∑ j, ∑ k, x j * x k * (∫ W, W i j * W i k ∂E) := by
  let T (i j k : Fin n) := fun W : Design n n => (x j * x k) * (W i j * W i k)
  have good (i j k : Fin n) : Integrable (T i j k) E := (h.2 i j k).1.const_mul _
  have hx (W : Design n n) : mag (W *ᵥ x) = ∑ i, ∑ j, ∑ k, T i j k W := by
    simp only [mag,Matrix.mulVec,dotProduct,sq,Finset.sum_mul,Finset.mul_sum,T]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => by ring
  have h2 (i j : Fin n) : Integrable (fun W => ∑ k, T i j k W) E :=
    integrable_finsetSum _ fun k _ => good i j k
  have h1 (i : Fin n) : Integrable (fun W => ∑ j, ∑ k, T i j k W) E :=
    integrable_finsetSum _ fun j _ => h2 i j
  simp_rw [hx]
  rw [integral_finsetSum _ (fun i _ => h1 i)]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [integral_finsetSum _ (fun j _ => h2 i j)]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [integral_finsetSum _ (fun k _ => good i j k)]
  exact Finset.sum_congr rfl fun k _ => integral_const_mul _ _

theorem transfer36 {E F : expected n} (he : isotropic E) (hf : isotropic F) (x : Col n) :
    (∫ W, mag (W *ᵥ x) ∂E) = ∫ W, mag (W *ᵥ x) ∂F := by
  rw [expand36 he,expand36 hf]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  rw [(he.2 i j k).2,(hf.2 i j k).2]

theorem quad36 (x : Col n) : ((colVec x).transpose * colVec x) 0 0 = mag x := by
  simp [mag,colVec,Matrix.mul_apply,pow_two]

theorem mv36 (W : Design n n) (v : Col n) :
    W * colVec v = colVec (W *ᵥ v) := by
  ext i j
  simp [colVec,Matrix.mul_apply,Matrix.mulVec,dotProduct]

theorem bridge36 (x : Col n) :
    (∫ w, (Matrix.transpose (colVec x) * Matrix.transpose (toSquareMatrix w) *
          toSquareMatrix w * colVec x) 0 0 ∂gaussianMatrixMeasure n) =
      ∫ W, mag (W *ᵥ x) ∂law36 n := by
  have hm : Measurable (fun W : Design n n => mag (W *ᵥ x)) := by
    unfold mag Matrix.mulVec dotProduct
    exact Finset.measurable_fun_sum _ fun i _ =>
      (Finset.measurable_fun_sum _ fun j _ => Matrix.measurable_apply.mul measurable_const).pow_const 2
  rw [law36,integral_map m36.aemeasurable hm.aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards with w
  rw [← transpose_mul,Matrix.mul_assoc,mv36,quad36]

theorem solution : Audit.A10265.claim_36 ↔ Audit.A10265s36.claim_1 := by
  constructor
  · intro h n hn x
    rw [bridge36,quad36]
    exact h n (law36 n) hn (iso36 n) x
  · intro h n E hn he x
    have hx := h n hn x
    rw [bridge36,quad36] at hx
    exact (transfer36 he (iso36 n) x).trans hx

end Sub.S11259
