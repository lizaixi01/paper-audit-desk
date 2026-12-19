import Mathlib
import Audit.A6993

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8413

lemma mulVec_pathGraph3 (x : Fin 3 → ℝ) :
    ((SimpleGraph.pathGraph 3).adjMatrix ℝ).mulVec x = ![x 1, x 0 + x 2, x 1] := by
  funext i
  fin_cases i
  · show (∑ j, (if (SimpleGraph.pathGraph 3).Adj 0 j then (1:ℝ) else 0) * x j) = x 1
    rw [Fin.sum_univ_three]
    simp [SimpleGraph.pathGraph_adj]
  · show (∑ j, (if (SimpleGraph.pathGraph 3).Adj 1 j then (1:ℝ) else 0) * x j) = x 0 + x 2
    rw [Fin.sum_univ_three]
    simp [SimpleGraph.pathGraph_adj]
  · show (∑ j, (if (SimpleGraph.pathGraph 3).Adj 2 j then (1:ℝ) else 0) * x j) = x 1
    rw [Fin.sum_univ_three]
    simp [SimpleGraph.pathGraph_adj]

lemma le_sqrt_two_of_eigen_pathGraph3 (μ : ℝ) (y : Fin 3 → ℝ) (hy0 : y ≠ 0)
    (hye : ((SimpleGraph.pathGraph 3).adjMatrix ℝ).mulVec y = μ • y) :
    μ ≤ Real.sqrt 2 := by
  rw [mulVec_pathGraph3] at hye
  have e0 : y 1 = μ * y 0 := by
    have h1 := congrFun hye 0
    simpa using h1
  have e1 : y 0 + y 2 = μ * y 1 := by
    have h1 := congrFun hye 1
    simpa using h1
  have e2 : y 1 = μ * y 2 := by
    have h1 := congrFun hye 2
    simpa using h1
  have hS : 0 < y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hy0
    fin_cases i
    · have hi0 : y 0 ≠ 0 := hi
      have hpos := sq_pos_of_ne_zero hi0
      linarith [sq_nonneg (y 1), sq_nonneg (y 2)]
    · have hi1 : y 1 ≠ 0 := hi
      have hpos := sq_pos_of_ne_zero hi1
      linarith [sq_nonneg (y 0), sq_nonneg (y 2)]
    · have hi2 : y 2 ≠ 0 := hi
      have hpos := sq_pos_of_ne_zero hi2
      linarith [sq_nonneg (y 0), sq_nonneg (y 1)]
  have hkey : μ ^ 2 * (y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2) ≤
      2 * (y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2) := by
    have hsq : (μ * y 0) ^ 2 + (μ * y 1) ^ 2 + (μ * y 2) ^ 2 =
        y 1 ^ 2 + (y 0 + y 2) ^ 2 + y 1 ^ 2 := by
      rw [← e0, ← e1, ← e2]
    have hle : y 1 ^ 2 + (y 0 + y 2) ^ 2 + y 1 ^ 2 ≤
        2 * (y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2) := by
      nlinarith [sq_nonneg (y 0 - y 2)]
    have hmul : μ ^ 2 * (y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2) =
        (μ * y 0) ^ 2 + (μ * y 1) ^ 2 + (μ * y 2) ^ 2 := by ring
    rw [hmul, hsq]
    exact hle
  have hμ2 : μ ^ 2 ≤ 2 := le_of_mul_le_mul_right hkey hS
  have hsq2 : μ ^ 2 ≤ (Real.sqrt 2) ^ 2 := by
    rw [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]
    exact hμ2
  exact le_trans (le_abs_self μ) (abs_le_of_sq_le_sq hsq2 (Real.sqrt_nonneg 2))

lemma vec_sqrt_two : ∀ i : Fin 3,
    ![Real.sqrt 2, (1:ℝ) + 1, Real.sqrt 2] i =
      (Real.sqrt 2 • ![1, Real.sqrt 2, 1]) i := by
  intro i
  fin_cases i <;>
    simp [Real.mul_self_sqrt (show (0:ℝ) ≤ 2 by norm_num)] <;> norm_num

lemma lambdaMax_pathGraph3 :
    Audit.A6993.lambdaMax ((SimpleGraph.pathGraph 3).adjMatrix ℝ) = Real.sqrt 2 := by
  have hmem : Real.sqrt 2 ∈
      Audit.A6993.eigenSet ((SimpleGraph.pathGraph 3).adjMatrix ℝ) := by
    refine ⟨![1, Real.sqrt 2, 1], ?_, ?_⟩
    · intro h
      have h0 := congrFun h 0
      simp at h0
    · rw [mulVec_pathGraph3]
      funext i
      exact vec_sqrt_two i
  have hupper : ∀ μ ∈ Audit.A6993.eigenSet ((SimpleGraph.pathGraph 3).adjMatrix ℝ),
      μ ≤ Real.sqrt 2 := by
    intro μ hμ
    obtain ⟨y, hy0, hye⟩ := hμ
    exact le_sqrt_two_of_eigen_pathGraph3 μ y hy0 hye
  exact IsGreatest.csSup_eq ⟨hmem, hupper⟩

lemma mulVec_comap_pathGraph3 (x : ULift (Fin 3) → ℝ) (v : ULift (Fin 3)) :
    (((SimpleGraph.pathGraph 3).comap ULift.down).adjMatrix ℝ).mulVec x v =
    ((SimpleGraph.pathGraph 3).adjMatrix ℝ).mulVec (fun i => x (ULift.up i))
      (ULift.down v) := by
  show (∑ j, (if (SimpleGraph.pathGraph 3).Adj (ULift.down v) (ULift.down j)
      then (1:ℝ) else 0) * x j) =
    ∑ i, (if (SimpleGraph.pathGraph 3).Adj (ULift.down v) i
      then (1:ℝ) else 0) * x (ULift.up i)
  exact Fintype.sum_equiv Equiv.ulift _ _ (fun j => by simp [ULift.up_down])

lemma lambdaMax_comap_pathGraph3 :
    Audit.A6993.lambdaMax
      (((SimpleGraph.pathGraph 3).comap ULift.down).adjMatrix ℝ) = Real.sqrt 2 := by
  have hmem : Real.sqrt 2 ∈ Audit.A6993.eigenSet
      (((SimpleGraph.pathGraph 3).comap ULift.down).adjMatrix ℝ) := by
    refine ⟨fun v => ![1, Real.sqrt 2, 1] (ULift.down v), ?_, ?_⟩
    · intro h
      have h0 := congrFun h (ULift.up 0)
      simp at h0
    · funext v
      rw [mulVec_comap_pathGraph3]
      show ((SimpleGraph.pathGraph 3).adjMatrix ℝ).mulVec ![1, Real.sqrt 2, 1]
          (ULift.down v) =
        (Real.sqrt 2 • fun v => ![1, Real.sqrt 2, 1] (ULift.down v)) v
      rw [mulVec_pathGraph3]
      exact vec_sqrt_two (ULift.down v)
  have hupper : ∀ μ ∈ Audit.A6993.eigenSet
      (((SimpleGraph.pathGraph 3).comap ULift.down).adjMatrix ℝ),
      μ ≤ Real.sqrt 2 := by
    intro μ hμ
    obtain ⟨x, hx0, hxe⟩ := hμ
    apply le_sqrt_two_of_eigen_pathGraph3 μ (fun i => x (ULift.up i))
    · intro hy
      apply hx0
      funext v
      have h2 := congrFun hy (ULift.down v)
      simpa using h2
    · funext i
      have h1 := congrFun hxe (ULift.up i)
      rw [mulVec_comap_pathGraph3] at h1
      simpa using h1
  exact IsGreatest.csSup_eq ⟨hmem, hupper⟩

theorem refute_claim_16 : ¬ Audit.A6993.claim_16 := by
  intro h
  obtain ⟨-, -, h3, -⟩ := h (ULift (Fin 3))
    ((SimpleGraph.pathGraph 3).comap ULift.down) (0 : ℝ) (le_refl 0) (by norm_num)
  have heq : Audit.A6993.lambdaMaxG ((SimpleGraph.pathGraph 3).comap ULift.down)
        (0 : ℝ) =
      Audit.A6993.lambdaMax
        (((SimpleGraph.pathGraph 3).comap ULift.down).adjMatrix ℝ) := by
    unfold Audit.A6993.lambdaMaxG
    congr 1
    simp [Audit.A6993.aMatrix]
  obtain ⟨C, d, -, hd⟩ := h3 heq
  rw [lambdaMax_comap_pathGraph3] at hd
  have hne := irrational_sqrt_two.ne_int (d : ℤ)
  rw [← hd] at hne
  exact hne (by simp)

end Sub.S8413
