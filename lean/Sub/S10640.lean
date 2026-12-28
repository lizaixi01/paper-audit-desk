import Mathlib
import Audit.A2580

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10640

/-
引理六点二的参数函数 r 以正实数子类型 {ε : ℝ // 0 < ε} 为定义域，对应原文的每个正误差。
假设只涉及二倍维数、对角元全为二分之一的正交投影，
结论适用于任意维数的复自伴零对角矩阵。允许零维。
原文的坐标投影之和为恒等矩阵，故每个坐标恰属于一个投影。
这里的 isPaving 用染色表示归属，允许空色类即零投影，两侧遮去其他坐标就是双侧压缩。
opBound 在单位向量上给出的长度上界等价于算子范数上界，量化所有非负上界
等价于取范数本身再用误差非负性放宽。先按原矩阵的范数归一化，
再固定配对染色，所以染色不依赖之后选用的上界。
-/

open Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

lemma p28_bound {n : ℕ} (A : Audit.A2580.Mat n) {b : ℝ} (hb : 0 ≤ b) :
    Audit.A2580.opBound A b ↔ ‖A‖ ≤ b := by
  rw [Matrix.cstar_norm_def]
  constructor
  · intro h
    apply ContinuousLinearMap.opNorm_le_of_unit_norm hb
    intro x hx
    have h1 : (∑ i, Complex.normSq (x.ofLp i)) = 1 := by
      simp only [Complex.normSq_eq_norm_sq, ← EuclideanSpace.norm_sq_eq, hx, one_pow]
    rw [EuclideanSpace.norm_eq, Matrix.ofLp_toEuclideanCLM]
    simpa only [Complex.normSq_eq_norm_sq] using h x.ofLp h1
  · intro h x hx
    let v : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 x
    have hv : ‖v‖ = 1 := by
      rw [EuclideanSpace.norm_eq]
      simp only [Complex.normSq_eq_norm_sq] at hx
      change Real.sqrt (∑ i, ‖x i‖ ^ 2) = 1
      rw [hx, Real.sqrt_one]
    have ht := (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin n) A).le_opNorm v
    rw [hv, mul_one, EuclideanSpace.norm_eq, Matrix.ofLp_toEuclideanCLM] at ht
    simp only [Complex.normSq_eq_norm_sq]
    exact ht.trans h

lemma p28_projection_norm {n : ℕ} (Q : Audit.A2580.Mat n)
    (hQ : Q.IsHermitian) (hid : Q * Q = Q) : ‖Q‖ ≤ 1 := by
  have h := (Matrix.isHermitian_iff_isSelfAdjoint.mp hQ).norm_mul_self
  rw [hid] at h
  nlinarith [sq_nonneg (‖Q‖ - 1)]

lemma p28_sqrt {n : ℕ} (A : Audit.A2580.Mat n) (ha : A.IsHermitian)
    (hn : ‖A‖ ≤ 1) :
    ∃ B : Audit.A2580.Mat n, B.IsHermitian ∧ B * B = 1 - A * A ∧ B * A = A * B := by
  have hs := Matrix.isHermitian_iff_isSelfAdjoint.mp ha
  have hpos : 0 ≤ 1 - A * A := by
    apply sub_nonneg.mpr
    apply (CStarAlgebra.norm_le_one_iff_of_nonneg _ ?_).mp
    · rw [hs.norm_mul_self]
      exact pow_le_one₀ (norm_nonneg _) hn
    · simpa only [hs.star_eq] using star_mul_self_nonneg A
  refine ⟨CFC.sqrt (1 - A * A), ?_, CFC.sqrt_mul_sqrt_self _ hpos, ?_⟩
  · exact (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).isHermitian
  · have hc : Commute (1 - A * A) A :=
      (Commute.one_left A).sub_left ((Commute.refl A).mul_left (Commute.refl A))
    rw [CFC.sqrt_eq_cfc]
    exact (hc.cfc_nnreal NNReal.sqrt).eq

-- 先拼成自伴对合，再加恒等矩阵并除以二。
lemma p28_dilation {n : ℕ} (A : Audit.A2580.Mat n) (ha : A.IsHermitian)
    (hn : ‖A‖ ≤ 1) (hz : ∀ i, A i i = 0) :
    ∃ (Q : Audit.A2580.Mat (2*n)) (f g : Fin n → Fin (2*n)),
      Q.IsHermitian ∧ Q * Q = Q ∧ (∀ i, Q i i = 1/2) ∧
      Function.Injective f ∧ Function.Injective g ∧
      Q.submatrix f f = (1/2 : ℝ) • (1 + A) ∧
      Q.submatrix g g = (1/2 : ℝ) • (1 + -A) := by
  obtain ⟨B, hb, hbb, hba⟩ := p28_sqrt A ha hn
  let S := Matrix.fromBlocks A B B (-A)
  have hs : S.IsHermitian := ha.fromBlocks hb.eq ha.neg
  have hss : S * S = 1 := by
    unfold S
    rw [Matrix.fromBlocks_multiply, hbb, hba, mul_neg, neg_mul, neg_mul_neg]
    simp [hba]
  let P := (1/2 : ℝ) • (1 + S)
  have hp : P.IsHermitian :=
    (Matrix.isHermitian_one.add hs).smul (by simp [isSelfAdjoint_iff])
  have hpp : P * P = P := by
    unfold P
    rw [smul_mul_assoc, mul_smul_comm, add_mul, one_mul, mul_add, mul_one, hss]
    module
  let e : Fin n ⊕ Fin n ≃ Fin (2*n) :=
    finSumFinEquiv.trans (finCongr (two_mul n).symm)
  refine ⟨P.submatrix e.symm e.symm, e ∘ Sum.inl, e ∘ Sum.inr,
    hp.submatrix _, ?_, ?_, e.injective.comp Sum.inl_injective,
    e.injective.comp Sum.inr_injective, ?_, ?_⟩
  · rw [Matrix.submatrix_mul_equiv, hpp]
  · intro i
    change P (e.symm i) (e.symm i) = 1/2
    have hd : ∀ k, S k k = 0 := by
      rintro (k|k) <;> simp [S, hz]
    simp [P, hd, Complex.real_smul]
  · ext i j
    simp [P, S, Matrix.one_apply]
  · ext i j
    simp [P, S, Matrix.one_apply]

-- 单个色类的双侧压缩。
noncomputable def p28_cut {n k : ℕ} (c : Fin n → Fin k) (j : Fin k)
    (A : Audit.A2580.Mat n) : Audit.A2580.Mat n :=
  Matrix.of fun x y => if c x = j ∧ c y = j then A x y else 0

lemma p28_cut_eq {n k : ℕ} (c : Fin n → Fin k) (j : Fin k)
    (A : Audit.A2580.Mat n) :
    p28_cut c j A =
      (Matrix.diagonal fun i => if c i = j then (1 : ℂ) else 0)ᴴ * A *
      (Matrix.diagonal fun i => if c i = j then (1 : ℂ) else 0) := by
  ext x y
  rw [Matrix.mul_diagonal, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul]
  by_cases hx : c x = j <;> by_cases hy : c y = j <;> simp [p28_cut, hx, hy]

lemma p28_cut_herm {n k : ℕ} (c : Fin n → Fin k) (j : Fin k)
    {A : Audit.A2580.Mat n} (ha : A.IsHermitian) :
    (p28_cut c j A).IsHermitian := by
  rw [p28_cut_eq]
  exact Matrix.isHermitian_conjTranspose_mul_mul _ ha

lemma p28_cut_one {n k : ℕ} (c : Fin n → Fin k) (j : Fin k) :
    ‖p28_cut c j 1‖ ≤ 1 := by
  have h : p28_cut c j 1 =
      Matrix.diagonal (fun i => if c i = j then (1 : ℂ) else 0) := by
    ext i l
    by_cases he : i = l
    · subst l
      simp [p28_cut]
    · simp [p28_cut, Matrix.one_apply, he]
  rw [h, Matrix.l2_opNorm_diagonal]
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  intro i
  split <;> simp

lemma p28_cut_pos {n k : ℕ} (c : Fin n → Fin k) (j : Fin k)
    {A : Audit.A2580.Mat n} (ha : A.PosSemidef) :
    (p28_cut c j A).PosSemidef := by
  rw [p28_cut_eq]
  exact ha.conjTranspose_mul_mul_same _

-- 从投影的一个色类取得序上界，并将它限制到某一半的细分色类。
lemma p28_upper {m n k l : ℕ} (Q : Audit.A2580.Mat m) (hq : Q.PosSemidef)
    (c : Fin m → Fin k) (j : Fin k) (ε : ℝ) (he : 0 < ε)
    (hn : ‖p28_cut c j Q‖ ≤ (1 + ε)/2)
    (A : Audit.A2580.Mat n) (f : Fin n → Fin m) (hf : Function.Injective f)
    (hblock : Q.submatrix f f = (1/2 : ℝ) • (1 + A))
    (d : Fin n → Fin l) (s : Fin l) (hd : ∀ x, d x = s → c (f x) = j) :
    p28_cut d s A ≤ ε • p28_cut d s 1 := by
  have hle := (CStarAlgebra.norm_le_iff_le_algebraMap _ (by positivity : 0 ≤ (1 + ε)/2)
    (Matrix.nonneg_iff_posSemidef.mpr (p28_cut_pos c j hq))).mp hn
  rw [Algebra.algebraMap_eq_smul_one] at hle
  have hp := p28_cut_pos d s ((Matrix.le_iff.mp hle).submatrix f)
  apply Matrix.le_iff.mpr
  convert hp.add hp using 1
  ext x y
  have hb : Q (f x) (f y) = ((1/2 : ℝ) • (1 + A)) x y :=
    congrArg (fun M : Audit.A2580.Mat n => M x y) hblock
  by_cases hxy : d x = s ∧ d y = s
  · simp [p28_cut, hxy.1, hxy.2, hd x hxy.1, hd y hxy.2, hb, Complex.real_smul,
      Matrix.one_apply, hf.eq_iff]
    split <;> ring
  · simp [p28_cut, hxy]

lemma p28_squeeze {n k : ℕ} (A : Audit.A2580.Mat n) (ha : A.IsHermitian)
    (d : Fin n → Fin k) (s : Fin k) (ε : ℝ) (he : 0 < ε)
    (hu : p28_cut d s A ≤ ε • p28_cut d s 1)
    (hl : p28_cut d s (-A) ≤ ε • p28_cut d s 1) :
    ‖p28_cut d s A‖ ≤ ε := by
  have hneg : p28_cut d s (-A) = -p28_cut d s A := by
    simp only [p28_cut_eq, mul_neg, neg_mul]
  rw [hneg, neg_le] at hl
  have h := IsSelfAdjoint.norm_le_max_of_le_of_le hl hu
    (Matrix.isHermitian_iff_isSelfAdjoint.mp (p28_cut_herm d s ha))
  rw [norm_neg, max_self, norm_smul, Real.norm_of_nonneg he.le] at h
  exact h.trans (mul_le_of_le_one_right he.le (p28_cut_one d s))

-- 两半分别给出正负两个方向的估计，配对后对同一个压缩同时成立。
lemma p28_pairs {n k : ℕ} (A : Audit.A2580.Mat n) (ha : A.IsHermitian)
    (hn : ‖A‖ ≤ 1) (hz : ∀ i, A i i = 0) (ε : ℝ) (he : 0 < ε)
    (hp : ∀ Q : Audit.A2580.Mat (2*n), Q.IsHermitian → Q * Q = Q →
      (∀ i, Q i i = 1/2) → Audit.A2580.isPaving Q k ((1 + ε)/2)) :
    ∃ d : Fin n → Fin (k ^ 2), ∀ s, ‖p28_cut d s A‖ ≤ ε := by
  obtain ⟨Q, f, g, hq, hid, hd, hf, hg, hfq, hgq⟩ := p28_dilation A ha hn hz
  have hpos : Q.PosSemidef := by
    have h := Matrix.posSemidef_conjTranspose_mul_self Q
    rwa [hq.eq, hid] at h
  obtain ⟨c, hc⟩ := hp Q hq hid hd
  have hnorm (j : Fin k) : ‖p28_cut c j Q‖ ≤ (1+ε)/2 := by
    apply (p28_bound _ (by positivity : 0 ≤ (1+ε)/2)).mp
    have h := hc j 1 zero_le_one ((p28_bound Q zero_le_one).mpr
      (p28_projection_norm Q hq hid))
    rw [mul_one] at h
    exact h
  let e : Fin k × Fin k ≃ Fin (k ^ 2) :=
    finProdFinEquiv.trans (finCongr (sq k).symm)
  let d := fun i => e (c (f i), c (g i))
  refine ⟨d, fun s => ?_⟩
  have hpair (x : Fin n) (hx : d x = s) : (c (f x), c (g x)) = e.symm s := by
    rw [← hx]
    exact (e.symm_apply_apply _).symm
  apply p28_squeeze A ha d s ε he
  · exact p28_upper Q hpos c (e.symm s).1 ε he (hnorm _) A f hf hfq d s
      (fun x hx => congrArg Prod.fst (hpair x hx))
  · exact p28_upper Q hpos c (e.symm s).2 ε he (hnorm _) (-A) g hg hgq d s
      (fun x hx => congrArg Prod.snd (hpair x hx))

theorem prove_claim_28 : Audit.A2580.claim_28 := by
  intro r hp n T ht hz ε
  have he := ε.property
  let A := ‖T‖⁻¹ • T
  have ha : A.IsHermitian := ht.smul (by simp [isSelfAdjoint_iff])
  have hn : ‖A‖ ≤ 1 := by
    unfold A
    rw [norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ ‖T‖⁻¹)]
    exact inv_mul_le_one_of_le₀ le_rfl (norm_nonneg _)
  have hdiag (i : Fin n) : A i i = 0 := by simp [A, hz]
  obtain ⟨d, hd⟩ := p28_pairs (k := r ε) A ha hn hdiag ε.val he
    (fun Q hq hid hhalf => hp n Q hq hid hhalf ε)
  refine ⟨d, fun s b hb htB => ?_⟩
  have hscale : ‖T‖ • A = T := by
    by_cases h : ‖T‖ = 0
    · simp [norm_eq_zero.mp h]
    · exact smul_inv_smul₀ h T
  have hcut : p28_cut d s T = ‖T‖ • p28_cut d s A := by
    rw [p28_cut_eq, p28_cut_eq, ← smul_mul_assoc, ← mul_smul_comm, hscale]
  apply (p28_bound (p28_cut d s T) (mul_nonneg he.le hb)).mpr
  rw [hcut, norm_smul, Real.norm_of_nonneg (norm_nonneg _), mul_comm ε.val]
  exact mul_le_mul ((p28_bound T hb).mp htB) (hd s) (norm_nonneg _) hb

end Sub.S10640
