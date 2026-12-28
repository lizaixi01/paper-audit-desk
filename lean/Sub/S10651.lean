import Mathlib
import Audit.A4849

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10651

/-
依论文推论 4.9 后的提醒，非对称的边端点表达式在每条无向边上取两个方向。
这里用有序相邻点对 Audit.A4849.edgePairs 同时纳入这两个值。
最大值与最小值要求边集非空，原文隐含图有边，命题用 hE 显式给出这一假设。
原文的 λ(A_α) 对应 Audit.A4849.lambdaMaxG，即实对称矩阵 αD + (1−α)A
所有具有非零实特征向量的实特征值的上确界，亦即最大代数特征值。
用度向量作比较，不除以度数，因此允许孤立点和不连通图。
-/

open Matrix

-- 若非零非负向量满足下方的逐点不等式，则有一个实特征值至少为下界。
-- 否则平移后的矩阵应当正定，与在该向量上的二次型非正矛盾。
lemma eigenvalue_ge_of_subsolution {V : Type*} [Fintype V] [DecidableEq V]
    {M : Matrix V V ℝ} (hM : M.IsHermitian) {d : V → ℝ} (hd : 0 ≤ d)
    (hd0 : d ≠ 0) {L : ℝ} (hL : L • d ≤ M *ᵥ d) :
    ∃ μ ∈ Audit.A4849.eigenSet M, L ≤ μ := by
  let B : Matrix V V ℝ := L • (1 : Matrix V V ℝ) - M
  have hB : B.IsHermitian := (isHermitian_one.smul (show IsSelfAdjoint L from rfl)).sub hM
  have hbad : ¬ B.PosDef := by
    intro hp
    have hpos := hp.dotProduct_mulVec_pos hd0
    rw [star_trivial, show B *ᵥ d = L • d - M *ᵥ d by
      simp only [B, sub_mulVec, smul_mulVec, one_mulVec], dotProduct_sub] at hpos
    exact (not_lt_of_ge (dotProduct_le_dotProduct_of_nonneg_left hL hd)) (sub_pos.mp hpos)
  rw [hB.posDef_iff_eigenvalues_pos] at hbad
  obtain ⟨i, hi⟩ := not_forall.mp hbad
  refine ⟨L - hB.eigenvalues i, ⟨(hB.eigenvectorBasis i).ofLp,
    (WithLp.ofLp_eq_zero 2).ne.mpr (hB.eigenvectorBasis.orthonormal.ne_zero i), ?_⟩,
    le_sub_iff_add_le.mpr (add_le_of_nonpos_right (le_of_not_gt hi))⟩
  have he := hB.mulVec_eigenvectorBasis i
  change (L • (1 : Matrix V V ℝ) - M) *ᵥ _ = _ at he
  rw [sub_mulVec, smul_mulVec, one_mulVec] at he
  rw [sub_smul, ← he, sub_sub_cancel]

-- 对任意实特征向量逐项取绝对值，再用对称性把矩阵转移到测试向量上。
lemma eigenvalue_test_le {V : Type*} [Fintype V] {M : Matrix V V ℝ}
    (hM : M.IsHermitian) (hm : ∀ i j, 0 ≤ M i j)
    {μ : ℝ} {x : V → ℝ} (he : M *ᵥ x = μ • x) {z : V → ℝ} (hz : 0 ≤ z) :
    μ * (z ⬝ᵥ |x|) ≤ |x| ⬝ᵥ M *ᵥ z := by
  have hcmp : μ • |x| ≤ M *ᵥ |x| := by
    intro i
    rw [Pi.smul_apply, smul_eq_mul, Pi.abs_apply]
    calc
      μ * |x i| ≤ |μ| * |x i| := mul_le_mul_of_nonneg_right (le_abs_self μ) (abs_nonneg _)
      _ = |(M *ᵥ x) i| := by rw [he, Pi.smul_apply, smul_eq_mul, abs_mul]
      _ ≤ ∑ j, |M i j * x j| := Finset.abs_sum_le_sum_abs _ _
      _ = (M *ᵥ |x|) i := by
        simp only [mulVec, dotProduct, abs_mul, abs_of_nonneg (hm i _), Pi.abs_apply]
  have hs := M.dotProduct_transpose_mulVec z |x|
  rw [(isHermitian_iff_isSymm.mp hM).eq] at hs
  rw [← hs, ← smul_eq_mul, ← dotProduct_smul]
  exact dotProduct_le_dotProduct_of_nonneg_left hcmp hz

-- 对正特征值先用全一向量测试，保证度向量与特征向量绝对值的内积严格为正。
lemma eigenvalue_le_of_rows {V : Type*} [Fintype V] {M : Matrix V V ℝ}
    (hM : M.IsHermitian) (hm : ∀ i j, 0 ≤ M i j) {d : V → ℝ}
    (hd : 0 ≤ d) (hrow : M *ᵥ 1 = d) {U : ℝ} (hu : 0 ≤ U) (hU : M *ᵥ d ≤ U • d)
    (μ : ℝ) (hμ : μ ∈ Audit.A4849.eigenSet M) : μ ≤ U := by
  obtain ⟨x, hx, he⟩ := hμ
  by_cases h : μ ≤ 0
  · exact h.trans hu
  have hxpos : 0 < (1 : V → ℝ) ⬝ᵥ |x| := by
    rw [one_dotProduct]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
    exact Finset.sum_pos' (fun j _ => abs_nonneg (x j))
      ⟨i, Finset.mem_univ _, abs_pos.mpr hi⟩
  have hpos : 0 < d ⬝ᵥ |x| := by
    have htest := eigenvalue_test_le hM hm he (show (0 : V → ℝ) ≤ 1 from zero_le_one)
    rw [hrow, dotProduct_comm |x| d] at htest
    exact (mul_pos (lt_of_not_ge h) hxpos).trans_le htest
  apply le_of_mul_le_mul_right _ hpos
  refine (eigenvalue_test_le hM hm he hd).trans ?_
  have htest := dotProduct_le_dotProduct_of_nonneg_left hU (abs_nonneg x)
  rw [dotProduct_smul, smul_eq_mul, dotProduct_comm |x| d] at htest
  exact htest

-- 将矩阵作用在度向量上的每个分量展开为全部出边的端点表达式之和。
lemma degree_mul_eq_sum {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (α : ℝ) (u : V) :
    (Audit.A4849.aMatrix G α *ᵥ (fun v => (G.degree v : ℝ))) u =
      ∑ v ∈ G.neighborFinset u, Audit.A4849.edgeTerm G α u v := by
  simp only [Audit.A4849.aMatrix, add_mulVec, smul_mulVec, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, SimpleGraph.degMatrix_mulVec_apply, SimpleGraph.adjMatrix_mulVec_apply,
    Audit.A4849.edgeTerm, Finset.sum_add_distrib, Finset.sum_const,
    SimpleGraph.card_neighborFinset_eq_degree, nsmul_eq_mul, ← Finset.mul_sum]
  ring

lemma row_sum_degree {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (α : ℝ) :
    Audit.A4849.aMatrix G α *ᵥ 1 = fun v => (G.degree v : ℝ) := by
  funext u
  simp only [Audit.A4849.aMatrix, add_mulVec, smul_mulVec, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, SimpleGraph.degMatrix_mulVec_apply, SimpleGraph.adjMatrix_mulVec_apply,
    Pi.one_apply, Finset.sum_const, SimpleGraph.card_neighborFinset_eq_degree, nsmul_eq_mul]
  ring

theorem prove_claim_19 : Audit.A4849.claim_19 := by
  intro V instF instD G instAdj α hα hα1 hE
  let M := Audit.A4849.aMatrix G α
  let d : V → ℝ := fun u => G.degree u
  let f : V × V → ℝ := fun p => Audit.A4849.edgeTerm G α p.1 p.2
  let L := (Audit.A4849.edgePairs G).inf' hE f
  let U := (Audit.A4849.edgePairs G).sup' hE f
  have hb : 0 ≤ 1 - α := sub_nonneg.mpr hα1
  have hm : ∀ i j, 0 ≤ M i j := by
    intro i j
    simp only [M, Audit.A4849.aMatrix, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      SimpleGraph.degMatrix, diagonal_apply, SimpleGraph.adjMatrix_apply]
    split_ifs <;> positivity
  have hd : 0 ≤ d := fun u => Nat.cast_nonneg _
  obtain ⟨⟨a, b⟩, hab⟩ := hE
  have ha : G.Adj a b := (Finset.mem_filter.mp hab).2
  have hd0 : d ≠ 0 := by
    have hda : 0 < d a := Nat.cast_pos.mpr ha.degree_pos_left
    exact fun heq => hda.ne' (congrFun heq a)
  have hu : 0 ≤ U := by
    refine le_trans ?_ (Finset.le_sup' f hab)
    change 0 ≤ α * (G.degree a : ℝ) + (1 - α) * (G.degree b : ℝ)
    positivity
  have hmem (u v : V) (hv : v ∈ G.neighborFinset u) :
      (u, v) ∈ Audit.A4849.edgePairs G :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, (G.mem_neighborFinset u v).mp hv⟩
  have hconst (u : V) (c : ℝ) : (c • d) u = ∑ _v ∈ G.neighborFinset u, c := by
    simp only [Pi.smul_apply, d, smul_eq_mul, Finset.sum_const,
      SimpleGraph.card_neighborFinset_eq_degree, nsmul_eq_mul, mul_comm]
  have hL : L • d ≤ M *ᵥ d := by
    intro u
    rw [hconst, degree_mul_eq_sum G α u]
    exact Finset.sum_le_sum fun v hv => Finset.inf'_le f (hmem u v hv)
  have hU : M *ᵥ d ≤ U • d := by
    intro u
    rw [hconst, degree_mul_eq_sum G α u]
    exact Finset.sum_le_sum fun v hv => Finset.le_sup' f (hmem u v hv)
  have hM := Audit.A4849.aMatrix_isHermitian G α
  obtain ⟨μ, hμ, hlow⟩ := eigenvalue_ge_of_subsolution hM hd hd0 hL
  have hub := eigenvalue_le_of_rows hM hm hd (row_sum_degree G α) hu hU
  exact ⟨csSup_le ⟨μ, hμ⟩ hub, hlow.trans (le_csSup ⟨U, hub⟩ hμ)⟩

end Sub.S10651
