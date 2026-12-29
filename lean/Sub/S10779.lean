import Audit.A3728
import Audit.A3728s12
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10779

open Filter Topology
private theorem linearGradient {d : ℕ} (a x : EuclideanSpace ℝ (Fin d)) :
    gradient (fun y => (InnerProductSpace.toDual ℝ _ a) y) x = a := by
  apply HasGradientAt.gradient
  rw [hasGradientAt_iff_hasFDerivAt]
  exact (InnerProductSpace.toDual ℝ _ a).hasFDerivAt

open Audit.A3728 Audit.A3728s12 Finset
open scoped InnerProductSpace
private theorem global_grad {N d : ℕ} (n : Fin N → ℕ) (F : Fin N → ClientVector d → ℝ)
    (w : ClientVector d) (h : ∀ k, DifferentiableAt ℝ (F k) w) :
    gradient (globalObjective n F) w = ∑ k, sampleWeight n k • gradient (F k) w := by
  apply HasGradientAt.gradient
  rw [hasGradientAt_iff_hasFDerivAt,map_sum]
  simp only [map_smul]
  have he : globalObjective n F = ∑ k, sampleWeight n k • F k := by
    funext x
    simp [globalObjective, Finset.sum_apply]
  rw [he]
  exact HasFDerivAt.sum (fun k _ => (h k).hasGradientAt.hasFDerivAt.const_smul _)

private theorem from_ratio (h : Audit.A3728s12.claim_1) {N d : ℕ}
    (n : Fin N → ℕ) (hn : 0 < ∑ k, n k) (v : Fin N → ClientVector d) :
    ‖∑ k, sampleWeight n k • v k‖^2 ≤ ∑ k, sampleWeight n k * ‖v k‖^2 := by
  let F : Fin N → ClientVector d → ℝ := fun k x => InnerProductSpace.toDual ℝ _ (v k) x
  have hf (k : Fin N) : DifferentiableAt ℝ (F k) 0 :=
    (InnerProductSpace.toDual ℝ _ (v k)).differentiableAt
  have vg (k : Fin N) : gradient (F k) 0 = v k := linearGradient _ _
  have ea : expectedLocalGradientSq n F 0 = ∑ k, sampleWeight n k * ‖v k‖^2 := by
    simp only [expectedLocalGradientSq,vg]
  have eb : globalGradientSq n F 0 = ‖∑ k, sampleWeight n k • v k‖^2 := by
    simp only [globalGradientSq,global_grad n F _ hf,vg]
  have pos : 0 ≤ expectedLocalGradientSq n F 0 := by
    rw [ea]
    exact sum_nonneg fun k _ => mul_nonneg (by unfold sampleWeight; positivity) (sq_nonneg _)
  rw [← ea,← eb]
  by_cases eq : expectedLocalGradientSq n F 0 = globalGradientSq n F 0
  · exact eq.ge
  by_cases nz : ‖gradient (globalObjective n F) 0‖ = 0
  · simpa only [globalGradientSq,nz,zero_pow (by decide : 2 ≠ 0)] using pos
  have p : 0 < globalGradientSq n F 0 := sq_pos_of_ne_zero nz
  have a := h N d n hn F ⟨0,Or.inr nz⟩ hf
  simp only [localDissimilarity,eq,ite_false] at a
  have b := Real.sq_sqrt (div_nonneg pos p.le)
  have hh : 1 ≤ expectedLocalGradientSq n F 0 / globalGradientSq n F 0 := by
    nlinarith
  exact (one_le_div p).mp hh

private theorem midpoint_bound (h : Audit.A3728s12.claim_1)
    {d : ℕ} (x y : ClientVector d) : 2 * ⟪x,y⟫_ℝ ≤ ‖x‖^2 + ‖y‖^2 := by
  have a := from_ratio h (N:=2) (d:=d) (fun _ => 1) (by simp) ![x,y]
  norm_num [sampleWeight,Fin.sum_univ_two] at a
  have eq : (1/2:ℝ) • x + (1/2:ℝ) • y = (1/2:ℝ) • (x+y) := (smul_add _ _ _).symm
  rw [eq,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<1/2),mul_pow,
    norm_add_sq_real] at a
  linarith

private theorem all_weights (h : Audit.A3728s12.claim_1)
    {N d : ℕ} (p : FedWeights (Fin N)) (v : Fin N → ClientVector d) :
    ‖fedMean p v‖^2 ≤ fedSquare p v := by
  let m := fedMean p v
  have a : ∑ i, p.weight i * (2*⟪v i,m⟫_ℝ) ≤
      ∑ i, p.weight i * (‖v i‖^2 + ‖m‖^2) :=
    sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (midpoint_bound h _ _) (p.nonnegative i)
  have val : ∑ i, p.weight i * (2*⟪v i,m⟫_ℝ) = 2 * ‖m‖^2 := by
    calc
      _ = ∑ i, 2*⟪p.weight i • v i,m⟫_ℝ := by
        apply sum_congr rfl
        intro i _
        rw [real_inner_smul_left]
        ring
      _ = 2*⟪m,m⟫_ℝ := by rw [← mul_sum,← sum_inner]; rfl
      _ = _ := by rw [real_inner_self_eq_norm_sq]
  rw [val] at a
  simp only [mul_add, sum_add_distrib,← sum_mul, p.total,one_mul] at a
  change ‖m‖^2 ≤ ∑ i, p.weight i * ‖v i‖^2
  linarith

theorem solution : Audit.A3728.claim_12 ↔ Audit.A3728s12.claim_1 := by
  constructor
  · intro h N d n hn F w hF
    have pos : (0:ℝ) < ∑ k, (n k : ℝ) := by exact_mod_cast hn
    let p : FedWeights (Fin N) :=
      ⟨sampleWeight n, fun i => by unfold sampleWeight; positivity, by
        unfold sampleWeight
        rw [← sum_div,div_self pos.ne']⟩
    let v : Fin N → ClientVector d := fun k => gradient (F k) w.val
    have ee : gradient (globalObjective n F) w.val = fedMean p v := global_grad n F _ hF
    have es : expectedLocalGradientSq n F w.val = fedSquare p v := rfl
    have eb : globalGradientSq n F w.val = ‖fedMean p v‖^2 := by rw [globalGradientSq,ee]
    apply h N d p v (localDissimilarity n F w)
    unfold localDissimilarity fedBValue
    rw [es,eb]
    by_cases r : fedSquare p v = ‖fedMean p v‖^2
    · simp [r]
    have hx := w.property
    unfold dissimilarityDefined at hx
    rw [es,eb,ee] at hx
    simp [r,hx.resolve_left r]
  · intro h N d p v b e
    unfold fedBValue at e
    split at e
    · exact le_of_eq (Option.some.inj e)
    split at e
    next nz =>
      rw [← Option.some.inj e]
      exact Real.one_le_sqrt.mpr (by exact (one_le_div (sq_pos_of_ne_zero nz)).mpr (all_weights h p v))
    next => contradiction

end Sub.S10779
