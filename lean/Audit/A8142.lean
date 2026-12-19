import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A8142

-- Basic Euclidean vector, support, restriction, and matrix helpers

noncomputable def l2Dot {ι : Type*} [Fintype ι] (x y : ι → ℝ) : ℝ :=
  ∑ i, x i * y i

noncomputable def l2NormSq {ι : Type*} [Fintype ι] (x : ι → ℝ) : ℝ :=
  ∑ i, (x i) ^ 2

noncomputable def l2Norm {ι : Type*} [Fintype ι] (x : ι → ℝ) : ℝ :=
  Real.sqrt (l2NormSq x)

def restrictVec {ι : Type*} [DecidableEq ι] (x : ι → ℝ) (Ω : Finset ι) : ι → ℝ :=
  fun i => if i ∈ Ω then x i else 0

noncomputable def vecSupp {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι → ℝ) : Finset ι :=
  Finset.univ.filter (fun i => x i ≠ 0)

def subCols {ι κ : Type*} (Φ : Matrix κ ι ℝ) (Ω : Finset ι) : Matrix κ Ω ℝ :=
  fun r c => Φ r c.1

noncomputable def gramMat {ι κ : Type*} [Fintype κ] (Φ : Matrix κ ι ℝ) (Ω : Finset ι) :
    Matrix Ω Ω ℝ :=
  (subCols Φ Ω).transpose * subCols Φ Ω

noncomputable def pinvCols {ι κ : Type*} [Fintype κ] [DecidableEq ι]
    (Φ : Matrix κ ι ℝ) (Ω : Finset ι) : Matrix Ω κ ℝ :=
  (gramMat Φ Ω)⁻¹ * (subCols Φ Ω).transpose

def IsMoorePenrose {κ τ : Type*} [Fintype κ] [Fintype τ]
    (A : Matrix κ τ ℝ) (P : Matrix τ κ ℝ) : Prop :=
  A * P * A = A ∧ P * A * P = P ∧
  (A * P).transpose = A * P ∧ (P * A).transpose = P * A

noncomputable def lsEst {ι κ : Type*} [Fintype κ] [DecidableEq ι]
    (Φ : Matrix κ ι ℝ) (Ω : Finset ι) (y : κ → ℝ) : ι → ℝ :=
  fun i => if h : i ∈ Ω then Matrix.mulVec (pinvCols Φ Ω) y ⟨i, h⟩ else 0

def extSub {ι : Type*} [DecidableEq ι] (Ω : Finset ι) (v : Ω → ℝ) : ι → ℝ :=
  fun i => if h : i ∈ Ω then v ⟨i, h⟩ else 0

-- Union-of-subspaces and structured sparsity model definitions

structure SubspaceModel (ι : Type*) [Fintype ι] [DecidableEq ι] where
  supports : Finset (Finset ι)
  supports_nonempty : supports.Nonempty

def inSubspaceModel {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : SubspaceModel ι) (x : ι → ℝ) : Prop :=
  ∃ Ω ∈ S.supports, ∀ i, i ∉ Ω → x i = 0

def subspaceOrderSum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : SubspaceModel ι) (B : ℕ) : Set (ι → ℝ) :=
  {x | ∃ f : Fin B → (ι → ℝ), (∀ r, inSubspaceModel S (f r)) ∧ x = ∑ r, f r}

def isSupportOfSubspaceOrderSum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : SubspaceModel ι) (B : ℕ) (Ω : Finset ι) : Prop :=
  ∃ T : Fin B → Finset ι, (∀ r, T r ∈ S.supports) ∧ Ω = Finset.univ.biUnion T

structure StructuredModel (ι : Type*) [Fintype ι] [DecidableEq ι] where
  supports : ℕ → Finset (Finset ι)
  supports_nonempty : ∀ K, (supports K).Nonempty
  card_eq : ∀ K, K ≤ Fintype.card ι → ∀ Ω ∈ supports K, Ω.card = K
  supports_gt : ∀ K, Fintype.card ι < K → supports K = {Finset.univ}

def toSubspaceModel {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : StructuredModel ι) (K : ℕ) : SubspaceModel ι where
  supports := M.supports K
  supports_nonempty := M.supports_nonempty K

def modelSet {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : StructuredModel ι) (K : ℕ) : Set (ι → ℝ) :=
  {x | inSubspaceModel (toSubspaceModel M K) x}

def orderSum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : StructuredModel ι) (K B : ℕ) : Set (ι → ℝ) :=
  subspaceOrderSum (toSubspaceModel M K) B

def isSupportOfOrderSum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : StructuredModel ι) (K B : ℕ) (Ω : Finset ι) : Prop :=
  isSupportOfSubspaceOrderSum (toSubspaceModel M K) B Ω

def HasSetRIP {ι κ : Type*} [Fintype ι] [Fintype κ]
    (S : Set (ι → ℝ)) (Φ : Matrix κ ι ℝ) (δ : ℝ) : Prop :=
  0 ≤ δ ∧ ∀ x ∈ S, (1 - δ) * l2NormSq x ≤ l2NormSq (Matrix.mulVec Φ x) ∧
    l2NormSq (Matrix.mulVec Φ x) ≤ (1 + δ) * l2NormSq x

def IsBestApproxSet {ι : Type*} [Fintype ι]
    (S : Set (ι → ℝ)) (approx : (ι → ℝ) → (ι → ℝ)) : Prop :=
  ∀ x, approx x ∈ S ∧ ∀ z ∈ S, l2Norm (x - approx x) ≤ l2Norm (x - z)

def IsModelApprox {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : StructuredModel ι) (approx : (ι → ℝ) → ℕ → (ι → ℝ)) : Prop :=
  ∀ K, IsBestApproxSet (modelSet M K) (fun x => approx x K)

noncomputable def modelError {ι : Type*} [Fintype ι] [DecidableEq ι]
    (_M : StructuredModel ι) (approx : (ι → ℝ) → ℕ → (ι → ℝ)) (K : ℕ) (x : ι → ℝ) : ℝ :=
  l2Norm (x - approx x K)

noncomputable def modelSeminorm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : StructuredModel ι) (approx : (ι → ℝ) → ℕ → (ι → ℝ)) (s : ℝ) (x : ι → ℝ) : ℝ :=
  sInf {G : ℝ | 0 ≤ G ∧ ∀ K : ℕ, 1 ≤ K → K ≤ Fintype.card ι →
    modelError M approx K x ≤ G * (K : ℝ) ^ (-s)}

def IsStructuredCompressible {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : StructuredModel ι) (approx : (ι → ℝ) → ℕ → (ι → ℝ)) (s : ℝ) (x : ι → ℝ) : Prop :=
  ∃ G : ℝ, 0 ≤ G ∧ ∀ K : ℕ, 1 ≤ K → K ≤ Fintype.card ι →
    modelError M approx K x ≤ G * (K : ℝ) ^ (-s)

def HasNAP {ι : Type*} [Fintype ι] [DecidableEq ι]
    (approx : (ι → ℝ) → ℕ → (ι → ℝ)) : Prop :=
  ∀ (x : ι → ℝ) (K K' : ℕ), 1 ≤ K → K < K' →
    vecSupp (approx x K) ⊆ vecSupp (approx x K')

def residualSet {ι : Type*} [Fintype ι] [DecidableEq ι]
    (approx : (ι → ℝ) → ℕ → (ι → ℝ)) (j K : ℕ) : Set (ι → ℝ) :=
  {u | ∃ x, u = approx x (j * K) - approx x ((j - 1) * K)}

def HasRAmP {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (approx : (ι → ℝ) → ℕ → (ι → ℝ)) (Φ : Matrix κ ι ℝ) (K : ℕ) (ε r : ℝ) : Prop :=
  0 ≤ ε ∧ ∀ j : ℕ, 1 ≤ j → j ≤ (Fintype.card ι + K - 1) / K →
    ∀ u ∈ residualSet approx j K,
      l2NormSq (Matrix.mulVec Φ u) ≤ (1 + ε) * (j : ℝ) ^ (2 * r) * l2NormSq u

def IsSubspaceCoSaMP {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (_S : SubspaceModel ι) (approx1 approx2 : (ι → ℝ) → (ι → ℝ))
    (Φ : Matrix κ ι ℝ) (y : κ → ℝ) (xhat : ℕ → (ι → ℝ)) : Prop :=
  xhat 0 = 0 ∧
  ∀ i : ℕ,
    let d := y - Matrix.mulVec Φ (xhat i)
    let e := Matrix.mulVec Φ.transpose d
    let Ω := vecSupp (approx2 e)
    let T := Ω ∪ vecSupp (xhat i)
    ∃ b : ι → ℝ,
      (∀ j, j ∉ T → b j = 0) ∧
      (∃ P : Matrix T κ ℝ, IsMoorePenrose (subCols Φ T) P ∧
        ∀ j (hj : j ∈ T), b j = Matrix.mulVec P y ⟨j, hj⟩) ∧
      xhat (i + 1) = approx1 b

-- Block-sparse model definitions

noncomputable def colNorm {J N : ℕ} (X : Fin J × Fin N → ℝ) (n : Fin N) : ℝ :=
  Real.sqrt (∑ j : Fin J, (X (j, n)) ^ 2)

noncomputable def mixedNorm22 {J N : ℕ} (X : Fin J × Fin N → ℝ) : ℝ :=
  Real.sqrt (∑ n : Fin N, (colNorm X n) ^ 2)

noncomputable def mixedNorm21 {J N : ℕ} (X : Fin J × Fin N → ℝ) : ℝ :=
  ∑ n : Fin N, colNorm X n

def blockSubspaceModel (J N K : ℕ) (hK : K ≤ N) : SubspaceModel (Fin J × Fin N) where
  supports :=
    ((Finset.univ : Finset (Fin N)).powersetCard K).image
      (fun Ω => (Finset.univ : Finset (Fin J)).product Ω)
  supports_nonempty := by
    have hne : ((Finset.univ : Finset (Fin N)).powersetCard K).Nonempty := by
      rw [Finset.powersetCard_nonempty]
      simpa using hK
    exact hne.image _

-- Binary wavelet tree definitions

abbrev isRootedTree {N : ℕ} (S : Finset (Fin N)) : Prop :=
  ∀ k : Fin N, k ∈ S → k.1 ≠ 0 → ⟨(k.1 - 1) / 2, by omega⟩ ∈ S

def treeSubtreeCount (N K : ℕ) : ℕ :=
  (((Finset.univ : Finset (Fin N)).powersetCard K).filter (fun S => isRootedTree S)).card

def treeResidualSupports (N K j : ℕ) : Finset (Finset (Fin N)) :=
  let s1 := (((Finset.univ : Finset (Fin N)).powersetCard (min ((j - 1) * K) N)).filter (fun S => isRootedTree S))
  let s2 := (((Finset.univ : Finset (Fin N)).powersetCard (min (j * K) N)).filter (fun S => isRootedTree S))
  ((s1.product s2).filter (fun p => p.1 ⊆ p.2)).image (fun p => p.2 \ p.1)

-- =========================================================================
-- Elementary l2, matrix, and Moore-Penrose lemmas
-- =========================================================================

lemma l2NormSq_nonneg {ι : Type*} [Fintype ι] (x : ι → ℝ) : 0 ≤ l2NormSq x :=
  Finset.sum_nonneg (fun _ _ => sq_nonneg _)

lemma l2Norm_nonneg {ι : Type*} [Fintype ι] (x : ι → ℝ) : 0 ≤ l2Norm x :=
  Real.sqrt_nonneg _

lemma l2Norm_sq {ι : Type*} [Fintype ι] (x : ι → ℝ) : (l2Norm x) ^ 2 = l2NormSq x :=
  Real.sq_sqrt (l2NormSq_nonneg x)

lemma l2Dot_self {ι : Type*} [Fintype ι] (x : ι → ℝ) : l2Dot x x = l2NormSq x := by
  simp only [l2Dot, l2NormSq, sq]

lemma l2Dot_comm {ι : Type*} [Fintype ι] (x y : ι → ℝ) : l2Dot x y = l2Dot y x := by
  simp only [l2Dot]
  refine Finset.sum_congr rfl ?_
  intro i _
  ring

lemma l2NormSq_zero {ι : Type*} [Fintype ι] : l2NormSq (0 : ι → ℝ) = 0 := by
  simp [l2NormSq]

lemma l2Norm_zero {ι : Type*} [Fintype ι] : l2Norm (0 : ι → ℝ) = 0 := by
  simp [l2Norm, l2NormSq_zero]

lemma l2NormSq_eq_zero_iff {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    l2NormSq x = 0 ↔ x = 0 := by
  constructor
  · intro h
    funext i
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (x j))).mp h i
      (Finset.mem_univ i)
    exact sq_eq_zero_iff.mp h1
  · intro h
    simp [h, l2NormSq]

lemma l2Norm_eq_zero_iff {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    l2Norm x = 0 ↔ x = 0 := by
  rw [l2Norm, Real.sqrt_eq_zero (l2NormSq_nonneg x), l2NormSq_eq_zero_iff]

lemma l2NormSq_smul {ι : Type*} [Fintype ι] (c : ℝ) (x : ι → ℝ) :
    l2NormSq (c • x) = c ^ 2 * l2NormSq x := by
  simp only [l2NormSq, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro i _
  ring

lemma l2Norm_smul {ι : Type*} [Fintype ι] (c : ℝ) (x : ι → ℝ) :
    l2Norm (c • x) = |c| * l2Norm x := by
  rw [l2Norm, l2NormSq_smul, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs, l2Norm]

lemma l2NormSq_neg {ι : Type*} [Fintype ι] (x : ι → ℝ) : l2NormSq (-x) = l2NormSq x := by
  simp [l2NormSq]

lemma l2Norm_neg {ι : Type*} [Fintype ι] (x : ι → ℝ) : l2Norm (-x) = l2Norm x := by
  simp [l2Norm, l2NormSq_neg]

lemma l2Norm_sub_comm {ι : Type*} [Fintype ι] (x y : ι → ℝ) :
    l2Norm (x - y) = l2Norm (y - x) := by
  rw [← neg_sub y x, l2Norm_neg]

lemma l2Dot_add_left {ι : Type*} [Fintype ι] (x y z : ι → ℝ) :
    l2Dot (x + y) z = l2Dot x z + l2Dot y z := by
  simp only [l2Dot, Pi.add_apply, add_mul, Finset.sum_add_distrib]

lemma l2Dot_add_right {ι : Type*} [Fintype ι] (x y z : ι → ℝ) :
    l2Dot x (y + z) = l2Dot x y + l2Dot x z := by
  simp only [l2Dot, Pi.add_apply, mul_add, Finset.sum_add_distrib]

lemma l2Dot_sub_left {ι : Type*} [Fintype ι] (x y z : ι → ℝ) :
    l2Dot (x - y) z = l2Dot x z - l2Dot y z := by
  simp only [l2Dot, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

lemma l2Dot_sub_right {ι : Type*} [Fintype ι] (x y z : ι → ℝ) :
    l2Dot x (y - z) = l2Dot x y - l2Dot x z := by
  simp only [l2Dot, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

lemma l2Dot_smul_left {ι : Type*} [Fintype ι] (c : ℝ) (x y : ι → ℝ) :
    l2Dot (c • x) y = c * l2Dot x y := by
  simp only [l2Dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro i _
  ring

lemma l2Dot_smul_right {ι : Type*} [Fintype ι] (c : ℝ) (x y : ι → ℝ) :
    l2Dot x (c • y) = c * l2Dot x y := by
  rw [l2Dot_comm, l2Dot_smul_left, l2Dot_comm]

lemma l2Dot_le_l2Norm_mul {ι : Type*} [Fintype ι] (x y : ι → ℝ) :
    l2Dot x y ≤ l2Norm x * l2Norm y := by
  have hsq : (l2Dot x y) ^ 2 ≤ l2NormSq x * l2NormSq y := by
    simpa [l2Dot, l2NormSq] using
      Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι) x y
  have h1 : l2Dot x y ≤ |l2Dot x y| := le_abs_self _
  have h2 : |l2Dot x y| ≤ l2Norm x * l2Norm y := by
    rw [← Real.sqrt_sq_eq_abs, l2Norm, l2Norm, ← Real.sqrt_mul (l2NormSq_nonneg x)]
    exact Real.sqrt_le_sqrt hsq
  exact le_trans h1 h2

lemma abs_l2Dot_le_l2Norm_mul {ι : Type*} [Fintype ι] (x y : ι → ℝ) :
    |l2Dot x y| ≤ l2Norm x * l2Norm y := by
  have hsq : (l2Dot x y) ^ 2 ≤ l2NormSq x * l2NormSq y := by
    simpa [l2Dot, l2NormSq] using
      Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι) x y
  rw [← Real.sqrt_sq_eq_abs, l2Norm, l2Norm, ← Real.sqrt_mul (l2NormSq_nonneg x)]
  exact Real.sqrt_le_sqrt hsq

lemma l2NormSq_add {ι : Type*} [Fintype ι] (x y : ι → ℝ) :
    l2NormSq (x + y) = l2NormSq x + 2 * l2Dot x y + l2NormSq y := by
  simp only [l2NormSq, l2Dot, Pi.add_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro i _
  ring

lemma l2NormSq_sub {ι : Type*} [Fintype ι] (x y : ι → ℝ) :
    l2NormSq (x - y) = l2NormSq x - 2 * l2Dot x y + l2NormSq y := by
  simp only [l2NormSq, l2Dot, Pi.sub_apply, Finset.mul_sum, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro i _
  ring

lemma l2Norm_add_le {ι : Type*} [Fintype ι] (x y : ι → ℝ) :
    l2Norm (x + y) ≤ l2Norm x + l2Norm y := by
  have hnonneg : 0 ≤ l2Norm x + l2Norm y := add_nonneg (l2Norm_nonneg x) (l2Norm_nonneg y)
  rw [l2Norm, Real.sqrt_le_left hnonneg, l2NormSq_add]
  have hd := l2Dot_le_l2Norm_mul x y
  have hsq : (l2Norm x + l2Norm y) ^ 2 = l2NormSq x + 2 * (l2Norm x * l2Norm y) + l2NormSq y := by
    nlinarith [l2Norm_sq x, l2Norm_sq y]
  linarith

lemma l2Norm_sub_le {ι : Type*} [Fintype ι] (x y : ι → ℝ) :
    l2Norm (x - y) ≤ l2Norm x + l2Norm y := by
  rw [sub_eq_add_neg, ← l2Norm_neg y]
  exact l2Norm_add_le x (-y)

lemma l2Norm_sub_ge_sub {ι : Type*} [Fintype ι] (x y : ι → ℝ) :
    l2Norm x - l2Norm y ≤ l2Norm (x - y) := by
  have h := l2Norm_add_le (x - y) y
  rw [sub_add_cancel] at h
  linarith

lemma l2Norm_sum_le {ι α : Type*} [Fintype ι] (s : Finset α) (f : α → (ι → ℝ)) :
    l2Norm (∑ a ∈ s, f a) ≤ ∑ a ∈ s, l2Norm (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [l2Norm_zero]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      linarith [l2Norm_add_le (f a) (∑ x ∈ s, f x)]

lemma l2Dot_mulVec_transpose {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix κ ι ℝ) (x : ι → ℝ) (u : κ → ℝ) :
    l2Dot (Matrix.mulVec A x) u = l2Dot x (Matrix.mulVec A.transpose u) := by
  simp only [l2Dot, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro i _
  refine Finset.sum_congr rfl ?_
  intro r _
  ring

lemma l2NormSq_restrict_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → ℝ) (Ω : Finset ι) :
    l2NormSq (restrictVec x Ω) ≤ l2NormSq x := by
  refine Finset.sum_le_sum ?_
  intro i _
  by_cases hi : i ∈ Ω
  · simp [restrictVec, hi]
  · simp [restrictVec, hi, sq_nonneg]

lemma l2Norm_restrict_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → ℝ) (Ω : Finset ι) :
    l2Norm (restrictVec x Ω) ≤ l2Norm x :=
  Real.sqrt_le_sqrt (l2NormSq_restrict_le x Ω)

lemma l2NormSq_restrict_mono {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → ℝ) {Ω₁ Ω₂ : Finset ι} (h : Ω₁ ⊆ Ω₂) :
    l2NormSq (restrictVec x Ω₁) ≤ l2NormSq (restrictVec x Ω₂) := by
  refine Finset.sum_le_sum ?_
  intro i _
  by_cases hi : i ∈ Ω₁
  · have hi2 : i ∈ Ω₂ := h hi
    simp [restrictVec, hi, hi2]
  · simp only [restrictVec, hi, ↓reduceIte]
    by_cases hi2 : i ∈ Ω₂
    · simp [hi2, sq_nonneg]
    · simp [hi2]

lemma l2Norm_restrict_mono {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → ℝ) {Ω₁ Ω₂ : Finset ι} (h : Ω₁ ⊆ Ω₂) :
    l2Norm (restrictVec x Ω₁) ≤ l2Norm (restrictVec x Ω₂) :=
  Real.sqrt_le_sqrt (l2NormSq_restrict_mono x h)

lemma l2NormSq_restrict_eq_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → ℝ) (Ω : Finset ι) :
    l2NormSq (restrictVec x Ω) = ∑ i ∈ Ω, (x i) ^ 2 := by
  simp only [l2NormSq, restrictVec]
  have hterm : ∀ i : ι, (if i ∈ Ω then x i else 0) ^ 2 = if i ∈ Ω then (x i) ^ 2 else 0 := by
    intro i; by_cases hi : i ∈ Ω <;> simp [hi]
  simp_rw [hterm]
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext i
  simp

lemma l2NormSq_add_disjoint {ι : Type*} [Fintype ι] [DecidableEq ι]
    {x y : ι → ℝ} (h : ∀ i, x i = 0 ∨ y i = 0) :
    l2NormSq (x + y) = l2NormSq x + l2NormSq y := by
  rw [l2NormSq_add]
  have hd : l2Dot x y = 0 := by
    refine Finset.sum_eq_zero ?_
    intro i _
    rcases h i with hx | hy
    · simp [hx]
    · simp [hy]
  linarith

lemma l2NormSq_sub_disjoint {ι : Type*} [Fintype ι] [DecidableEq ι]
    {x y : ι → ℝ} (h : ∀ i, x i = 0 ∨ y i = 0) :
    l2NormSq (x - y) = l2NormSq x + l2NormSq y := by
  rw [l2NormSq_sub]
  have hd : l2Dot x y = 0 := by
    refine Finset.sum_eq_zero ?_
    intro i _
    rcases h i with hx | hy
    · simp [hx]
    · simp [hy]
  linarith

lemma extSub_normSq {ι : Type*} [Fintype ι] [DecidableEq ι] (Ω : Finset ι) (v : Ω → ℝ) :
    l2NormSq (extSub Ω v) = l2NormSq v := by
  simp only [l2NormSq, extSub]
  have h1 : (∑ i : ι, (if h : i ∈ Ω then v ⟨i, h⟩ else 0) ^ 2) =
      ∑ i ∈ Ω, (if h : i ∈ Ω then (v ⟨i, h⟩) ^ 2 else 0) := by
    rw [← Finset.sum_subset (Finset.subset_univ Ω)]
    · refine Finset.sum_congr rfl ?_
      intro i hi
      simp [hi]
    · intro i _ hi
      simp [hi]
  rw [h1, ← Finset.sum_attach Ω]
  refine Finset.sum_congr rfl ?_
  intro i _
  simp [i.2]

lemma extSub_norm {ι : Type*} [Fintype ι] [DecidableEq ι] (Ω : Finset ι) (v : Ω → ℝ) :
    l2Norm (extSub Ω v) = l2Norm v := by
  simp [l2Norm, extSub_normSq]

lemma mulVec_subCols_eq {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (Φ : Matrix κ ι ℝ) (Ω : Finset ι) (v : Ω → ℝ) :
    Matrix.mulVec (subCols Φ Ω) v = Matrix.mulVec Φ (extSub Ω v) := by
  funext r
  simp only [Matrix.mulVec, dotProduct, subCols, extSub]
  have h1 : (∑ i : ι, Φ r i * (if h : i ∈ Ω then v ⟨i, h⟩ else 0)) =
      ∑ i ∈ Ω, (if h : i ∈ Ω then Φ r i * v ⟨i, h⟩ else 0) := by
    rw [← Finset.sum_subset (Finset.subset_univ Ω)]
    · refine Finset.sum_congr rfl ?_
      intro i hi
      simp [hi]
    · intro i _ hi
      simp [hi]
  rw [h1, ← Finset.sum_attach Ω]
  refine Finset.sum_congr rfl ?_
  intro i _
  simp [i.2]

lemma gramMat_dot_self {ι κ : Type*} [Fintype κ] [DecidableEq ι]
    (Φ : Matrix κ ι ℝ) (Ω : Finset ι) (v : Ω → ℝ) :
    l2Dot v (Matrix.mulVec (gramMat Φ Ω) v) = l2NormSq (Matrix.mulVec (subCols Φ Ω) v) := by
  rw [gramMat, ← Matrix.mulVec_mulVec, ← l2Dot_mulVec_transpose, l2Dot_self]

lemma gramMat_isSymm {ι κ : Type*} [Fintype κ] (Φ : Matrix κ ι ℝ) (Ω : Finset ι) :
    (gramMat Φ Ω).IsSymm := by
  rw [Matrix.IsSymm, gramMat, Matrix.transpose_mul, Matrix.transpose_transpose]

lemma gramMat_isUnit_of_rip {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (Φ : Matrix κ ι ℝ) (Ω : Finset ι) {δ : ℝ} (hδ1 : δ < 1)
    (hrip : ∀ v : Ω → ℝ, (1 - δ) * l2NormSq v ≤ l2NormSq (Matrix.mulVec (subCols Φ Ω) v)) :
    IsUnit (gramMat Φ Ω) := by
  have hinj : Function.Injective (Matrix.mulVecLin (gramMat Φ Ω)) := by
    intro v w hvw
    have hz : Matrix.mulVec (gramMat Φ Ω) (v - w) = 0 := by
      rw [Matrix.mulVec_sub]
      exact sub_eq_zero.mpr hvw
    have h0 : l2Dot (v - w) (Matrix.mulVec (gramMat Φ Ω) (v - w)) = 0 := by
      simp [hz, l2Dot]
    rw [gramMat_dot_self] at h0
    have hle := hrip (v - w)
    rw [h0] at hle
    have hns : l2NormSq (v - w) = 0 := by
      nlinarith [l2NormSq_nonneg (v - w)]
    exact sub_eq_zero.mp ((l2NormSq_eq_zero_iff (v - w)).mp hns)
  have hsurj : Function.Surjective (Matrix.mulVecLin (gramMat Φ Ω)) :=
    LinearMap.injective_iff_surjective.mp hinj
  have hbij : Function.Bijective (Matrix.mulVecLin (gramMat Φ Ω)) := ⟨hinj, hsurj⟩
  let e := LinearEquiv.ofBijective (Matrix.mulVecLin (gramMat Φ Ω)) hbij
  let Q : Matrix Ω Ω ℝ := LinearMap.toMatrix' e.symm.toLinearMap
  have hPQ : gramMat Φ Ω * Q = 1 := by
    ext i j
    have h1 : Matrix.mulVec (gramMat Φ Ω) (Matrix.mulVec Q (Pi.single j (1 : ℝ))) =
        Pi.single j (1 : ℝ) := by
      have hQapp : Matrix.mulVec Q (Pi.single j (1 : ℝ)) = e.symm (Pi.single j (1 : ℝ)) := by
        change Matrix.toLin' Q (Pi.single j (1 : ℝ)) = e.symm (Pi.single j (1 : ℝ))
        simp [Q]
      rw [hQapp]
      exact e.apply_symm_apply (Pi.single j (1 : ℝ))
    rw [Matrix.mulVec_mulVec] at h1
    have h2 := congr_fun h1 i
    simp [Matrix.mulVec_single, Matrix.col_apply] at h2
    by_cases hij : i = j
    · subst hij; simpa [Matrix.one_apply] using h2
    · simpa [Matrix.one_apply, hij] using h2
  have hQP : Q * gramMat Φ Ω = 1 := by
    ext i j
    have h1 : Matrix.mulVec Q (Matrix.mulVec (gramMat Φ Ω) (Pi.single j (1 : ℝ))) =
        Pi.single j (1 : ℝ) := by
      have hQapp : ∀ v, Matrix.mulVec Q v = e.symm v := fun v => by
        change Matrix.toLin' Q v = e.symm v
        simp [Q]
      rw [hQapp]
      exact e.symm_apply_apply (Pi.single j (1 : ℝ))
    rw [Matrix.mulVec_mulVec] at h1
    have h2 := congr_fun h1 i
    simp [Matrix.mulVec_single, Matrix.col_apply] at h2
    by_cases hij : i = j
    · subst hij; simpa [Matrix.one_apply] using h2
    · simpa [Matrix.one_apply, hij] using h2
  exact ⟨⟨gramMat Φ Ω, Q, hPQ, hQP⟩, rfl⟩

lemma gramMat_mul_inv {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (Φ : Matrix κ ι ℝ) (Ω : Finset ι) {δ : ℝ} (hδ1 : δ < 1)
    (hrip : ∀ v : Ω → ℝ, (1 - δ) * l2NormSq v ≤ l2NormSq (Matrix.mulVec (subCols Φ Ω) v)) :
    gramMat Φ Ω * (gramMat Φ Ω)⁻¹ = 1 := by
  have hu := gramMat_isUnit_of_rip Φ Ω hδ1 hrip
  exact Matrix.mul_nonsing_inv (gramMat Φ Ω) ((Matrix.isUnit_iff_isUnit_det _).mp hu)

lemma gramMat_inv_mul {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (Φ : Matrix κ ι ℝ) (Ω : Finset ι) {δ : ℝ} (hδ1 : δ < 1)
    (hrip : ∀ v : Ω → ℝ, (1 - δ) * l2NormSq v ≤ l2NormSq (Matrix.mulVec (subCols Φ Ω) v)) :
    (gramMat Φ Ω)⁻¹ * gramMat Φ Ω = 1 := by
  have hu := gramMat_isUnit_of_rip Φ Ω hδ1 hrip
  exact Matrix.nonsing_inv_mul (gramMat Φ Ω) ((Matrix.isUnit_iff_isUnit_det _).mp hu)

lemma isMoorePenrose_unique {κ τ : Type*} [Fintype κ] [Fintype τ]
    {A : Matrix κ τ ℝ} {P Q : Matrix τ κ ℝ}
    (hP : IsMoorePenrose A P) (hQ : IsMoorePenrose A Q) : P = Q := by
  rcases hP with ⟨hP1, hP2, hP3, hP4⟩
  rcases hQ with ⟨hQ1, hQ2, hQ3, hQ4⟩
  have hPA : P * A = Q * A := by
    calc P * A = P * (A * Q * A) := by rw [hQ1]
      _ = (P * A) * (Q * A) := by simp only [Matrix.mul_assoc]
      _ = (P * A).transpose * (Q * A).transpose := by
          conv_lhs => rw [← hP4, ← hQ4]
      _ = (Q * A * (P * A)).transpose := (Matrix.transpose_mul (Q * A) (P * A)).symm
      _ = (Q * (A * P * A)).transpose := by simp only [Matrix.mul_assoc]
      _ = (Q * A).transpose := by rw [hP1]
      _ = Q * A := hQ4
  have hAP : A * P = A * Q := by
    calc A * P = (A * Q * A) * P := by rw [hQ1]
      _ = (A * Q) * (A * P) := by simp only [Matrix.mul_assoc]
      _ = (A * Q).transpose * (A * P).transpose := by
          conv_lhs => rw [← hQ3, ← hP3]
      _ = (A * P * (A * Q)).transpose := (Matrix.transpose_mul (A * P) (A * Q)).symm
      _ = (A * P * A * Q).transpose := by simp only [Matrix.mul_assoc]
      _ = (A * Q).transpose := by rw [hP1]
      _ = A * Q := hQ3
  calc P = P * A * P := hP2.symm
    _ = Q * A * P := by rw [hPA]
    _ = Q * (A * P) := by rw [Matrix.mul_assoc]
    _ = Q * (A * Q) := by rw [hAP]
    _ = Q * A * Q := by rw [Matrix.mul_assoc]
    _ = Q := hQ2

lemma pinvCols_isMoorePenrose {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (Φ : Matrix κ ι ℝ) (Ω : Finset ι) {δ : ℝ} (hδ1 : δ < 1)
    (hrip : ∀ v : Ω → ℝ, (1 - δ) * l2NormSq v ≤ l2NormSq (Matrix.mulVec (subCols Φ Ω) v)) :
    IsMoorePenrose (subCols Φ Ω) (pinvCols Φ Ω) := by
  have hinvL := gramMat_inv_mul Φ Ω hδ1 hrip
  have hinvR := gramMat_mul_inv Φ Ω hδ1 hrip
  have hPA : pinvCols Φ Ω * subCols Φ Ω = 1 := by
    rw [pinvCols, Matrix.mul_assoc]
    exact hinvL
  have hsymG : (gramMat Φ Ω).IsSymm := gramMat_isSymm Φ Ω
  have hsymGi : (gramMat Φ Ω)⁻¹.IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, hsymG.eq]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Matrix.mul_assoc, hPA, Matrix.mul_one]
  · rw [hPA, Matrix.one_mul]
  · rw [pinvCols, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, hsymGi.eq, Matrix.mul_assoc]
  · rw [hPA, Matrix.transpose_one]

lemma subCols_rip_bounds {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (Φ : Matrix κ ι ℝ) (Ω : Finset ι) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (hrip : ∀ v : Ω → ℝ,
      (1 - δ) * l2NormSq v ≤ l2NormSq (Matrix.mulVec (subCols Φ Ω) v) ∧
      l2NormSq (Matrix.mulVec (subCols Φ Ω) v) ≤ (1 + δ) * l2NormSq v) :
    (∀ u : κ → ℝ, l2Norm (Matrix.mulVec (subCols Φ Ω).transpose u) ≤ Real.sqrt (1 + δ) * l2Norm u) ∧
    (∀ u : κ → ℝ, l2Norm (Matrix.mulVec (pinvCols Φ Ω) u) ≤
      (1 / Real.sqrt (1 - δ)) * l2Norm u) ∧
    (∀ u : Ω → ℝ, l2Norm (Matrix.mulVec (gramMat Φ Ω) u) ≤ (1 + δ) * l2Norm u) ∧
    (∀ u : Ω → ℝ, (1 - δ) * l2Norm u ≤ l2Norm (Matrix.mulVec (gramMat Φ Ω) u)) ∧
    (∀ u : Ω → ℝ, l2Norm (Matrix.mulVec (gramMat Φ Ω)⁻¹ u) ≤ (1 / (1 - δ)) * l2Norm u) ∧
    (∀ u : Ω → ℝ, (1 / (1 + δ)) * l2Norm u ≤ l2Norm (Matrix.mulVec (gramMat Φ Ω)⁻¹ u)) := by
  have hlow : ∀ v : Ω → ℝ, (1 - δ) * l2NormSq v ≤ l2NormSq (Matrix.mulVec (subCols Φ Ω) v) :=
    fun v => (hrip v).1
  have hhigh : ∀ v : Ω → ℝ, l2NormSq (Matrix.mulVec (subCols Φ Ω) v) ≤ (1 + δ) * l2NormSq v :=
    fun v => (hrip v).2
  have h1md : 0 < 1 - δ := by linarith
  have h1pd : 0 < 1 + δ := by linarith
  have hGmulR := gramMat_mul_inv Φ Ω hδ1 hlow
  have hGmulL := gramMat_inv_mul Φ Ω hδ1 hlow
  have hb1 : ∀ u : κ → ℝ,
      l2Norm (Matrix.mulVec (subCols Φ Ω).transpose u) ≤ Real.sqrt (1 + δ) * l2Norm u := by
    intro u
    set v := Matrix.mulVec (subCols Φ Ω).transpose u
    by_cases hv : l2Norm v = 0
    · rw [hv]; exact mul_nonneg (Real.sqrt_nonneg _) (l2Norm_nonneg _)
    · have hvpos : 0 < l2Norm v := lt_of_le_of_ne (l2Norm_nonneg v) (Ne.symm hv)
      have hsq : (l2Norm v) ^ 2 ≤ l2Norm (Matrix.mulVec (subCols Φ Ω) v) * l2Norm u := by
        rw [l2Norm_sq, ← l2Dot_self]
        calc l2Dot v v = l2Dot v (Matrix.mulVec (subCols Φ Ω).transpose u) := rfl
          _ = l2Dot (Matrix.mulVec (subCols Φ Ω) v) u := (l2Dot_mulVec_transpose _ _ _).symm
          _ ≤ l2Norm (Matrix.mulVec (subCols Φ Ω) v) * l2Norm u := l2Dot_le_l2Norm_mul _ _
      have hAv : l2Norm (Matrix.mulVec (subCols Φ Ω) v) ≤ Real.sqrt (1 + δ) * l2Norm v := by
        rw [l2Norm, l2Norm, ← Real.sqrt_mul (le_of_lt h1pd)]
        exact Real.sqrt_le_sqrt (hhigh v)
      have h2 : l2Norm v * l2Norm v ≤ l2Norm v * (Real.sqrt (1 + δ) * l2Norm u) := by
        have := mul_le_mul_of_nonneg_right hAv (l2Norm_nonneg u)
        linarith
      exact le_of_mul_le_mul_left h2 hvpos
  have hb2 : ∀ u : κ → ℝ,
      l2Norm (Matrix.mulVec (pinvCols Φ Ω) u) ≤ (1 / Real.sqrt (1 - δ)) * l2Norm u := by
    intro u
    set w := Matrix.mulVec (pinvCols Φ Ω) u
    have hGw : Matrix.mulVec (gramMat Φ Ω) w = Matrix.mulVec (subCols Φ Ω).transpose u := by
      show Matrix.mulVec (gramMat Φ Ω)
        (Matrix.mulVec ((gramMat Φ Ω)⁻¹ * (subCols Φ Ω).transpose) u) = _
      rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hGmulR, Matrix.one_mul]
    have hAw_sq : (l2Norm (Matrix.mulVec (subCols Φ Ω) w)) ^ 2 ≤
        l2Norm (Matrix.mulVec (subCols Φ Ω) w) * l2Norm u := by
      rw [l2Norm_sq, ← gramMat_dot_self, hGw, ← l2Dot_mulVec_transpose]
      exact l2Dot_le_l2Norm_mul _ _
    have hAw : l2Norm (Matrix.mulVec (subCols Φ Ω) w) ≤ l2Norm u := by
      by_cases h0 : l2Norm (Matrix.mulVec (subCols Φ Ω) w) = 0
      · rw [h0]; exact l2Norm_nonneg u
      · have hpos : 0 < l2Norm (Matrix.mulVec (subCols Φ Ω) w) :=
          lt_of_le_of_ne (l2Norm_nonneg _) (Ne.symm h0)
        exact le_of_mul_le_mul_left (by nlinarith) hpos
    have hws : (1 - δ) * l2NormSq w ≤ l2NormSq u := by
      calc (1 - δ) * l2NormSq w ≤ l2NormSq (Matrix.mulVec (subCols Φ Ω) w) := hlow w
        _ = (l2Norm (Matrix.mulVec (subCols Φ Ω) w)) ^ 2 := (l2Norm_sq _).symm
        _ ≤ (l2Norm u) ^ 2 := pow_le_pow_left₀ (l2Norm_nonneg _) hAw 2
        _ = l2NormSq u := l2Norm_sq u
    have hws' : l2NormSq w ≤ (1 / (1 - δ)) * l2NormSq u := by
      rw [one_div_mul_eq_div]
      exact (le_div_iff₀' h1md).mpr hws
    calc l2Norm w = Real.sqrt (l2NormSq w) := rfl
      _ ≤ Real.sqrt ((1 / (1 - δ)) * l2NormSq u) := Real.sqrt_le_sqrt hws'
      _ = Real.sqrt (1 / (1 - δ)) * l2Norm u := Real.sqrt_mul (by positivity) _
      _ = (1 / Real.sqrt (1 - δ)) * l2Norm u := by rw [one_div, Real.sqrt_inv, one_div]
  have hb3 : ∀ u : Ω → ℝ, l2Norm (Matrix.mulVec (gramMat Φ Ω) u) ≤ (1 + δ) * l2Norm u := by
    intro u
    set g := Matrix.mulVec (gramMat Φ Ω) u
    by_cases hg : l2NormSq g = 0
    · rw [l2Norm, hg, Real.sqrt_zero]; exact mul_nonneg (le_of_lt h1pd) (l2Norm_nonneg u)
    · have hgpos : 0 < l2NormSq g := lt_of_le_of_ne (l2NormSq_nonneg g) (Ne.symm hg)
      have hcs : (l2Dot g g) ^ 2 ≤
          l2Dot g (Matrix.mulVec (gramMat Φ Ω) g) * l2Dot u (Matrix.mulVec (gramMat Φ Ω) u) := by
        have hq : ∀ t : ℝ, 0 ≤ l2Dot (g + t • u) (Matrix.mulVec (gramMat Φ Ω) (g + t • u)) := by
          intro t
          rw [gramMat_dot_self]
          exact l2NormSq_nonneg _
        have hsym : l2Dot u (Matrix.mulVec (gramMat Φ Ω) g) =
            l2Dot g (Matrix.mulVec (gramMat Φ Ω) u) := by
          rw [l2Dot_mulVec_transpose, (gramMat_isSymm Φ Ω).eq, l2Dot_comm]
        have hexp : ∀ t : ℝ,
            l2Dot (g + t • u) (Matrix.mulVec (gramMat Φ Ω) (g + t • u)) =
            l2Dot g (Matrix.mulVec (gramMat Φ Ω) g) +
            2 * t * l2Dot g g +
            t ^ 2 * l2Dot u (Matrix.mulVec (gramMat Φ Ω) u) := by
          intro t
          rw [Matrix.mulVec_add, Matrix.mulVec_smul, l2Dot_add_left, l2Dot_add_right,
            l2Dot_add_right, l2Dot_smul_left, l2Dot_smul_right, l2Dot_smul_left,
            l2Dot_smul_right, hsym]
          change l2Dot g (Matrix.mulVec (gramMat Φ Ω) g) + t * l2Dot g g +
            (t * l2Dot g g + t * (t * l2Dot u (Matrix.mulVec (gramMat Φ Ω) u))) = _
          ring
        set a := l2Dot u (Matrix.mulVec (gramMat Φ Ω) u)
        set b := l2Dot g g
        set c := l2Dot g (Matrix.mulVec (gramMat Φ Ω) g)
        have ha_nn : 0 ≤ a := by
          change 0 ≤ l2Dot u (Matrix.mulVec (gramMat Φ Ω) u)
          rw [gramMat_dot_self]; exact l2NormSq_nonneg _
        by_cases ha0 : a = 0
        · have hb0 : b = 0 := by
            by_contra hbn
            have h := hq (-(c + 1) / (2 * b))
            rw [hexp, ha0] at h
            have heq : c + 2 * (-(c + 1) / (2 * b)) * b + (-(c + 1) / (2 * b)) ^ 2 * 0 = -1 := by
              field_simp [hbn]
              ring
            linarith
          simp [hb0, ha0]
        · have hapos : 0 < a := lt_of_le_of_ne ha_nn (Ne.symm ha0)
          have h := hq (-b / a)
          rw [hexp] at h
          have heq : a * (c + 2 * (-b / a) * b + (-b / a) ^ 2 * a) = a * c - b ^ 2 := by
            field_simp [ha0]
            ring
          nlinarith
      have hc_le : l2Dot g (Matrix.mulVec (gramMat Φ Ω) g) ≤ (1 + δ) * l2NormSq g := by
        rw [gramMat_dot_self]; exact hhigh g
      have ha_le : l2Dot u (Matrix.mulVec (gramMat Φ Ω) u) ≤ (1 + δ) * l2NormSq u := by
        rw [gramMat_dot_self]; exact hhigh u
      have hsq_le : (l2NormSq g) ^ 2 ≤ ((1 + δ) * l2NormSq g) * ((1 + δ) * l2NormSq u) := by
        have hstep : (l2NormSq g) ^ 2 ≤
            l2Dot g (Matrix.mulVec (gramMat Φ Ω) g) * l2Dot u (Matrix.mulVec (gramMat Φ Ω) u) := by
          rw [← l2Dot_self g]; exact hcs
        refine le_trans hstep (mul_le_mul hc_le ha_le ?_ ?_)
        · rw [gramMat_dot_self]; exact l2NormSq_nonneg _
        · exact mul_nonneg (le_of_lt h1pd) (l2NormSq_nonneg _)
      have hfin : l2NormSq g ≤ (1 + δ) ^ 2 * l2NormSq u := by nlinarith
      calc l2Norm g = Real.sqrt (l2NormSq g) := rfl
        _ ≤ Real.sqrt ((1 + δ) ^ 2 * l2NormSq u) := Real.sqrt_le_sqrt hfin
        _ = (1 + δ) * l2Norm u := by
            rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (le_of_lt h1pd), l2Norm]
  have hb4 : ∀ u : Ω → ℝ, (1 - δ) * l2Norm u ≤ l2Norm (Matrix.mulVec (gramMat Φ Ω) u) := by
    intro u
    by_cases hu : l2Norm u = 0
    · rw [hu, mul_zero]; exact l2Norm_nonneg _
    · have hupos : 0 < l2Norm u := lt_of_le_of_ne (l2Norm_nonneg u) (Ne.symm hu)
      have h1 : (1 - δ) * (l2Norm u) ^ 2 ≤ l2Norm u * l2Norm (Matrix.mulVec (gramMat Φ Ω) u) := by
        rw [l2Norm_sq]
        calc (1 - δ) * l2NormSq u ≤ l2NormSq (Matrix.mulVec (subCols Φ Ω) u) := hlow u
          _ = l2Dot u (Matrix.mulVec (gramMat Φ Ω) u) := (gramMat_dot_self _ _ _).symm
          _ ≤ l2Norm u * l2Norm (Matrix.mulVec (gramMat Φ Ω) u) := l2Dot_le_l2Norm_mul _ _
      exact le_of_mul_le_mul_left (by nlinarith) hupos
  have hb5 : ∀ u : Ω → ℝ,
      l2Norm (Matrix.mulVec (gramMat Φ Ω)⁻¹ u) ≤ (1 / (1 - δ)) * l2Norm u := by
    intro u
    have h := hb4 (Matrix.mulVec (gramMat Φ Ω)⁻¹ u)
    rw [Matrix.mulVec_mulVec, hGmulR, Matrix.one_mulVec] at h
    rw [one_div_mul_eq_div]
    exact (le_div_iff₀' h1md).mpr h
  have hb6 : ∀ u : Ω → ℝ,
      (1 / (1 + δ)) * l2Norm u ≤ l2Norm (Matrix.mulVec (gramMat Φ Ω)⁻¹ u) := by
    intro u
    have h := hb3 (Matrix.mulVec (gramMat Φ Ω)⁻¹ u)
    rw [Matrix.mulVec_mulVec, hGmulR, Matrix.one_mulVec] at h
    rw [one_div_mul_eq_div]
    exact (div_le_iff₀' h1pd).mpr h
  exact ⟨hb1, hb2, hb3, hb4, hb5, hb6⟩

-- Generalized cross-support RIP bound (used in Lemmas 2, 3, and 5)
lemma cross_rip_bound {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (Φ : Matrix κ ι ℝ) (Ω : Finset ι) (v : ι → ℝ) {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hv_disj : ∀ i ∈ Ω, v i = 0)
    (hrip : ∀ u : ι → ℝ, (∀ i, i ∉ Ω → u i = 0) →
      (1 - δ) * l2NormSq (u + v) ≤ l2NormSq (Matrix.mulVec Φ (u + v)) ∧
      l2NormSq (Matrix.mulVec Φ (u + v)) ≤ (1 + δ) * l2NormSq (u + v) ∧
      (1 - δ) * l2NormSq (u - v) ≤ l2NormSq (Matrix.mulVec Φ (u - v)) ∧
      l2NormSq (Matrix.mulVec Φ (u - v)) ≤ (1 + δ) * l2NormSq (u - v)) :
    l2Norm (Matrix.mulVec (subCols Φ Ω).transpose (Matrix.mulVec Φ v)) ≤ δ * l2Norm v := by
  set g := Matrix.mulVec (subCols Φ Ω).transpose (Matrix.mulVec Φ v)
  set u := extSub Ω g
  by_cases hg : l2Norm g = 0
  · rw [hg]; exact mul_nonneg hδ0 (l2Norm_nonneg v)
  · by_cases hv : l2Norm v = 0
    · have hvz : v = 0 := (l2Norm_eq_zero_iff v).mp hv
      simp [g, hvz, l2Norm_zero] at hg
    · have hgpos : 0 < l2Norm g := lt_of_le_of_ne (l2Norm_nonneg g) (Ne.symm hg)
      have hvpos : 0 < l2Norm v := lt_of_le_of_ne (l2Norm_nonneg v) (Ne.symm hv)
      set u' := (l2Norm g)⁻¹ • u
      set v' := (l2Norm v)⁻¹ • v
      have hu'_supp : ∀ i, i ∉ Ω → u' i = 0 := fun i hi => by simp [u', u, extSub, hi]
      have hdisj : ∀ i, u' i = 0 ∨ v' i = 0 := by
        intro i
        by_cases hi : i ∈ Ω
        · right; simp [v', hv_disj i hi]
        · left; exact hu'_supp i hi
      have hdisj_smul : ∀ i, ((l2Norm v / l2Norm g) • u) i = 0 ∨ v i = 0 := by
        intro i
        by_cases hi : i ∈ Ω
        · right; exact hv_disj i hi
        · left; simp [u, extSub, hi]
      set t := l2Norm v / l2Norm g
      have htpos : 0 < t := div_pos hvpos hgpos
      have ht_supp : ∀ i, i ∉ Ω → (t • u) i = 0 := fun i hi => by simp [u, extSub, hi]
      have hhr := hrip (t • u) ht_supp
      have hns_add : l2NormSq (t • u + v) = 2 * l2NormSq v := by
        rw [l2NormSq_add_disjoint hdisj_smul, l2NormSq_smul, extSub_normSq,
          ← l2Norm_sq g, ← l2Norm_sq v]
        have : t ^ 2 * (l2Norm g) ^ 2 = (l2Norm v) ^ 2 := by
          simp only [t]; field_simp [hg]
        linarith
      have hns_sub : l2NormSq (t • u - v) = 2 * l2NormSq v := by
        rw [l2NormSq_sub_disjoint hdisj_smul, l2NormSq_smul, extSub_normSq,
          ← l2Norm_sq g, ← l2Norm_sq v]
        have : t ^ 2 * (l2Norm g) ^ 2 = (l2Norm v) ^ 2 := by
          simp only [t]; field_simp [hg]
        linarith
      have hpar : 4 * l2Dot (Matrix.mulVec Φ (t • u)) (Matrix.mulVec Φ v) =
          l2NormSq (Matrix.mulVec Φ (t • u + v)) - l2NormSq (Matrix.mulVec Φ (t • u - v)) := by
        rw [Matrix.mulVec_add, Matrix.mulVec_sub, l2NormSq_add, l2NormSq_sub]
        ring
      have hdot : l2Dot (Matrix.mulVec Φ (t • u)) (Matrix.mulVec Φ v) =
          l2Norm g * l2Norm v := by
        rw [Matrix.mulVec_smul, l2Dot_smul_left, ← mulVec_subCols_eq, l2Dot_mulVec_transpose,
          show Matrix.mulVec (subCols Φ Ω).transpose (Matrix.mulVec Φ v) = g from rfl,
          l2Dot_self, ← l2Norm_sq g]
        simp only [t]; field_simp [hg]
      have hbound : 4 * (l2Norm g * l2Norm v) ≤ 4 * δ * l2NormSq v := by
        have hup : l2NormSq (Matrix.mulVec Φ (t • u + v)) ≤ (1 + δ) * (2 * l2NormSq v) := by
          rw [← hns_add]; exact hhr.2.1
        have hlo : (1 - δ) * (2 * l2NormSq v) ≤ l2NormSq (Matrix.mulVec Φ (t • u - v)) := by
          rw [← hns_sub]; exact hhr.2.2.1
        linarith [hdot, hpar, hup, hlo]
      rw [← l2Norm_sq v] at hbound
      nlinarith

-- Helpers for SubspaceModel and orderSum

lemma inSubspaceModel_zero {ι : Type*} [Fintype ι] [DecidableEq ι] (S : SubspaceModel ι) :
    inSubspaceModel S 0 := by
  obtain ⟨Ω, hΩ⟩ := S.supports_nonempty
  exact ⟨Ω, hΩ, fun _ _ => rfl⟩

lemma inSubspaceModel_neg {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : SubspaceModel ι} {x : ι → ℝ} (hx : inSubspaceModel S x) :
    inSubspaceModel S (-x) := by
  obtain ⟨Ω, hΩ, hsupp⟩ := hx
  exact ⟨Ω, hΩ, fun i hi => by simp [hsupp i hi]⟩

lemma inSubspaceModel_restrict {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : SubspaceModel ι} {x : ι → ℝ} (hx : inSubspaceModel S x) (A : Finset ι) :
    inSubspaceModel S (restrictVec x A) := by
  obtain ⟨Ω, hΩ, hsupp⟩ := hx
  refine ⟨Ω, hΩ, fun i hi => ?_⟩
  simp [restrictVec, hsupp i hi]

lemma inSubspaceModel_of_supp_sub {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : SubspaceModel ι} {Ω : Finset ι} (hΩ : Ω ∈ S.supports)
    {x : ι → ℝ} (hx : ∀ i, i ∉ Ω → x i = 0) :
    inSubspaceModel S x :=
  ⟨Ω, hΩ, hx⟩

lemma subspaceOrderSum_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : SubspaceModel ι) (B : ℕ) : (0 : ι → ℝ) ∈ subspaceOrderSum S B :=
  ⟨fun _ => 0, fun _ => inSubspaceModel_zero S, by simp⟩

lemma subspaceOrderSum_neg {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : SubspaceModel ι} {B : ℕ} {x : ι → ℝ} (hx : x ∈ subspaceOrderSum S B) :
    -x ∈ subspaceOrderSum S B := by
  obtain ⟨f, hf, rfl⟩ := hx
  exact ⟨fun r => -f r, fun r => inSubspaceModel_neg (hf r), by simp⟩

lemma subspaceOrderSum_mono {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : SubspaceModel ι} {B₁ B₂ : ℕ} (h : B₁ ≤ B₂) {x : ι → ℝ}
    (hx : x ∈ subspaceOrderSum S B₁) : x ∈ subspaceOrderSum S B₂ := by
  obtain ⟨f, hf, rfl⟩ := hx
  refine ⟨fun r => if hr : r.1 < B₁ then f ⟨r.1, hr⟩ else 0, ?_, ?_⟩
  · intro r
    by_cases hr : r.1 < B₁
    · simp [hr, hf]
    · simp [hr, inSubspaceModel_zero]
  · calc (∑ i : Fin B₁, f i)
        = ∑ i ∈ Finset.range B₁, if hr : i < B₁ then f ⟨i, hr⟩ else 0 := by
          rw [← Fin.sum_univ_eq_sum_range (fun i => if hr : i < B₁ then f ⟨i, hr⟩ else 0)]
          refine Finset.sum_congr rfl ?_
          intro i _
          simp [i.2]
      _ = ∑ i ∈ Finset.range B₂, if hr : i < B₁ then f ⟨i, hr⟩ else 0 := by
          refine Finset.sum_subset (Finset.range_mono h) ?_
          intro i _ hi
          have hnot : ¬ i < B₁ := by simpa [Finset.mem_range] using hi
          simp [hnot]
      _ = ∑ r : Fin B₂, if hr : r.1 < B₁ then f ⟨r.1, hr⟩ else 0 :=
          (Fin.sum_univ_eq_sum_range (fun i => if hr : i < B₁ then f ⟨i, hr⟩ else 0) B₂).symm

lemma subspaceOrderSum_add {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : SubspaceModel ι} {B₁ B₂ : ℕ} {x y : ι → ℝ}
    (hx : x ∈ subspaceOrderSum S B₁) (hy : y ∈ subspaceOrderSum S B₂) :
    x + y ∈ subspaceOrderSum S (B₁ + B₂) := by
  obtain ⟨f, hf, rfl⟩ := hx
  obtain ⟨g, hg, rfl⟩ := hy
  refine ⟨Fin.append f g, ?_, ?_⟩
  · intro r
    induction r using Fin.addCases with
    | left i => simpa [Fin.append_left] using hf i
    | right j => simpa [Fin.append_right] using hg j
  · simp [Fin.sum_univ_add, Fin.append_left, Fin.append_right]

lemma subspaceOrderSum_sub {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : SubspaceModel ι} {B₁ B₂ : ℕ} {x y : ι → ℝ}
    (hx : x ∈ subspaceOrderSum S B₁) (hy : y ∈ subspaceOrderSum S B₂) :
    x - y ∈ subspaceOrderSum S (B₁ + B₂) := by
  rw [sub_eq_add_neg]
  exact subspaceOrderSum_add hx (subspaceOrderSum_neg hy)

lemma subspaceOrderSum_of_single {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : SubspaceModel ι} {x : ι → ℝ} (hx : inSubspaceModel S x) :
    x ∈ subspaceOrderSum S 1 :=
  ⟨fun _ => x, fun _ => hx, by simp⟩

lemma subspaceOrderSum_exists_support {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : SubspaceModel ι} {B : ℕ} {x : ι → ℝ} (hx : x ∈ subspaceOrderSum S B) :
    ∃ Ω : Finset ι, isSupportOfSubspaceOrderSum S B Ω ∧ ∀ i, i ∉ Ω → x i = 0 := by
  obtain ⟨f, hf, rfl⟩ := hx
  choose T hT hsupp using hf
  refine ⟨Finset.univ.biUnion T, ⟨T, hT, rfl⟩, ?_⟩
  intro i hi
  rw [Finset.sum_apply]
  refine Finset.sum_eq_zero ?_
  intro r _
  refine hsupp r i ?_
  intro hmem
  exact hi (Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ r, hmem⟩)

lemma mem_subspaceOrderSum_of_supp_sub {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : SubspaceModel ι} {B : ℕ} {Ω : Finset ι}
    (hΩ : isSupportOfSubspaceOrderSum S B Ω)
    {x : ι → ℝ} (hx : ∀ i, i ∉ Ω → x i = 0) :
    x ∈ subspaceOrderSum S B := by
  obtain ⟨T, hT, rfl⟩ := hΩ
  classical
  let f : Fin B → (ι → ℝ) := fun r i =>
    if i ∈ T r ∧ ∀ r' : Fin B, r' < r → i ∉ T r' then x i else 0
  refine ⟨f, ?_, ?_⟩
  · intro r
    refine ⟨T r, hT r, ?_⟩
    intro i hi
    simp [f, hi]
  · funext i
    rw [Finset.sum_apply]
    by_cases hmem : i ∈ Finset.univ.biUnion T
    · obtain ⟨r0, _, hr0⟩ := Finset.mem_biUnion.mp hmem
      let A := Finset.univ.filter (fun r : Fin B => i ∈ T r)
      have hAne : A.Nonempty := ⟨r0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr0⟩⟩
      let rmin := A.min' hAne
      have hrmin_mem : i ∈ T rmin := (Finset.mem_filter.mp (Finset.min'_mem A hAne)).2
      have hfrmin : f rmin i = x i := by
        have hlt : ∀ r' : Fin B, r' < rmin → i ∉ T r' := by
          intro r' hr' htr'
          have := Finset.min'_le A r' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, htr'⟩)
          exact not_lt_of_ge this hr'
        exact ite_eq_left ⟨hrmin_mem, hlt⟩
      have hother : ∀ r : Fin B, r ≠ rmin → f r i = 0 := by
        intro r hr
        by_cases htr : i ∈ T r
        · have hle : rmin ≤ r := Finset.min'_le A r (Finset.mem_filter.mpr ⟨Finset.mem_univ _, htr⟩)
          have hlt : rmin < r := lt_of_le_of_ne hle hr.symm
          have hnot : ¬ (∀ r' : Fin B, r' < r → i ∉ T r') := fun h => h rmin hlt hrmin_mem
          simp [f, htr, hnot]
        · simp [f, htr]
      rw [Finset.sum_eq_single rmin (fun r _ hr => hother r hr)
        (fun h => absurd (Finset.mem_univ rmin) h), hfrmin]
    · rw [hx i hmem]
      symm
      refine Finset.sum_eq_zero ?_
      intro r _
      have hnot : i ∉ T r := fun h => hmem (Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ r, h⟩)
      simp [f, hnot]

lemma subspaceOrderSum_restrict {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : SubspaceModel ι} {B : ℕ} {x : ι → ℝ} (hx : x ∈ subspaceOrderSum S B) (A : Finset ι) :
    restrictVec x A ∈ subspaceOrderSum S B := by
  obtain ⟨Ω, hΩ, hsupp⟩ := subspaceOrderSum_exists_support hx
  refine mem_subspaceOrderSum_of_supp_sub hΩ ?_
  intro i hi
  simp [restrictVec, hsupp i hi]

lemma subspaceOrderSum_rip_sub {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    {S : SubspaceModel ι} {B : ℕ} {Φ : Matrix κ ι ℝ} {δ : ℝ}
    (hrip : HasSetRIP (subspaceOrderSum S B) Φ δ)
    {Ω : Finset ι} (hΩ : ∃ Ω0, isSupportOfSubspaceOrderSum S B Ω0 ∧ Ω ⊆ Ω0) :
    ∀ v : Ω → ℝ,
      (1 - δ) * l2NormSq v ≤ l2NormSq (Matrix.mulVec (subCols Φ Ω) v) ∧
      l2NormSq (Matrix.mulVec (subCols Φ Ω) v) ≤ (1 + δ) * l2NormSq v := by
  obtain ⟨Ω0, hΩ0, hsub⟩ := hΩ
  intro v
  have hv_mem : extSub Ω v ∈ subspaceOrderSum S B := by
    refine mem_subspaceOrderSum_of_supp_sub hΩ0 ?_
    intro i hi
    have : i ∉ Ω := fun h => hi (hsub h)
    simp [extSub, this]
  rw [mulVec_subCols_eq, ← extSub_normSq Ω v]
  exact hrip.2 (extSub Ω v) hv_mem

lemma bestApprox_eq_restrict_on_supp {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : SubspaceModel ι} {B : ℕ} {approx : (ι → ℝ) → (ι → ℝ)}
    (happrox : IsBestApproxSet (subspaceOrderSum S B) approx) (x : ι → ℝ) :
    approx x = restrictVec x (vecSupp (approx x)) := by
  have ⟨hmem, hmin⟩ := happrox x
  have hrmem : restrictVec x (vecSupp (approx x)) ∈ subspaceOrderSum S B := by
    obtain ⟨Ω, hΩ, hsupp⟩ := subspaceOrderSum_exists_support hmem
    refine mem_subspaceOrderSum_of_supp_sub hΩ ?_
    intro i hi
    have hnot : i ∉ vecSupp (approx x) := by
      simp [vecSupp, hsupp i hi]
    simp [restrictVec, hnot]
  have hle := hmin (restrictVec x (vecSupp (approx x))) hrmem
  have hsq : l2NormSq (x - approx x) ≤ l2NormSq (x - restrictVec x (vecSupp (approx x))) := by
    have := pow_le_pow_left₀ (l2Norm_nonneg _) hle 2
    rwa [l2Norm_sq, l2Norm_sq] at this
  have hsplit : ∀ i : ι, (x i - restrictVec x (vecSupp (approx x)) i) ^ 2 ≤
      (x i - approx x i) ^ 2 := by
    intro i
    by_cases hi : approx x i = 0
    · simp [restrictVec, vecSupp, hi]
    · simp [restrictVec, vecSupp, hi, sq_nonneg]
  have heq_sum : ∑ i : ι, ((x i - approx x i) ^ 2 -
      (x i - restrictVec x (vecSupp (approx x)) i) ^ 2) = 0 := by
    have hnn : ∀ i ∈ (Finset.univ : Finset ι),
        0 ≤ (x i - approx x i) ^ 2 - (x i - restrictVec x (vecSupp (approx x)) i) ^ 2 :=
      fun i _ => sub_nonneg.mpr (hsplit i)
    have hle0 : ∑ i : ι, ((x i - approx x i) ^ 2 -
        (x i - restrictVec x (vecSupp (approx x)) i) ^ 2) ≤ 0 := by
      rw [Finset.sum_sub_distrib]
      exact sub_nonpos.mpr hsq
    exact le_antisymm hle0 (Finset.sum_nonneg hnn)
  funext i
  have hi0 := (Finset.sum_eq_zero_iff_of_nonneg
    (fun j _ => sub_nonneg.mpr (hsplit j))).mp heq_sum i (Finset.mem_univ i)
  by_cases hi : approx x i = 0
  · simp [restrictVec, vecSupp, hi]
  · have : (x i - approx x i) ^ 2 = 0 := by
      have h0 : (x i - approx x i) ^ 2 - 0 = 0 := by
        simpa [restrictVec, vecSupp, hi] using hi0
      linarith
    have hx : x i = approx x i := sub_eq_zero.mp (sq_eq_zero_iff.mp this)
    simp [restrictVec, vecSupp, hi, hx]

lemma bestApprox_norm_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : SubspaceModel ι} {B : ℕ} {approx : (ι → ℝ) → (ι → ℝ)}
    (happrox : IsBestApproxSet (subspaceOrderSum S B) approx) (x : ι → ℝ) :
    l2Norm (approx x) ≤ l2Norm x := by
  rw [bestApprox_eq_restrict_on_supp happrox x]
  exact l2Norm_restrict_le x _

lemma bestApprox_modelSet_eq_restrict {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : StructuredModel ι} {approx : (ι → ℝ) → ℕ → (ι → ℝ)}
    (happrox : IsModelApprox M approx) (K : ℕ) (x : ι → ℝ) :
    approx x K = restrictVec x (vecSupp (approx x K)) := by
  have hiff : ∀ z : ι → ℝ, z ∈ modelSet M K ↔ z ∈ orderSum M K 1 := by
    intro z
    constructor
    · exact subspaceOrderSum_of_single
    · rintro ⟨f, hf, rfl⟩
      show inSubspaceModel (toSubspaceModel M K) (∑ r : Fin 1, f r)
      simpa [Fin.sum_univ_one] using hf 0
  have hb : IsBestApproxSet (orderSum M K 1) (fun v => approx v K) := by
    intro v
    refine ⟨(hiff _).mp (happrox K v).1, ?_⟩
    intro z hz
    exact (happrox K v).2 z ((hiff z).mpr hz)
  exact bestApprox_eq_restrict_on_supp hb x

-- General harmonic sum bound: sum_{j=2}^m 1/j <= ln m
lemma harmonic_tail_le_log (m : ℕ) (hm : 1 ≤ m) :
    ∑ j ∈ Finset.Icc 2 m, (1 : ℝ) / (j : ℝ) ≤ Real.log (m : ℝ) := by
  induction m with
  | zero => omega
  | succ k ih =>
      by_cases hk : k = 0
      · subst hk; simp
      · have hk1 : 1 ≤ k := by omega
        have hstep : (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) := by
          have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
          have hkp1pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
          rw [← Real.log_div (ne_of_gt hkp1pos) (ne_of_gt hkpos)]
          have h1 : Real.log ((k : ℝ) / ((k + 1 : ℕ) : ℝ)) ≤ (k : ℝ) / ((k + 1 : ℕ) : ℝ) - 1 :=
            Real.log_le_sub_one_of_pos (div_pos hkpos hkp1pos)
          have h2 : Real.log ((k : ℝ) / ((k + 1 : ℕ) : ℝ)) =
              -Real.log (((k + 1 : ℕ) : ℝ) / (k : ℝ)) := by
            rw [← Real.log_inv, inv_div]
          have h3 : (k : ℝ) / ((k + 1 : ℕ) : ℝ) - 1 = -(1 / ((k + 1 : ℕ) : ℝ)) := by
            push_cast; field_simp; ring
          linarith
        have hIcc : Finset.Icc 2 (k + 1) = insert (k + 1) (Finset.Icc 2 k) := by
          ext x
          simp only [Finset.mem_Icc, Finset.mem_insert]
          omega
        have hnot : k + 1 ∉ Finset.Icc 2 k := by simp
        rw [hIcc, Finset.sum_insert hnot]
        linarith [ih hk1]

-- =========================================================================
-- Core Lemmas 1-6 (in subspaceModel generality for reuse in Theorems 4 & 6)
-- =========================================================================

lemma subspace_id_bound {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (S : SubspaceModel ι) (approx2 : (ι → ℝ) → (ι → ℝ))
    (Φ : Matrix κ ι ℝ) (s : ι → ℝ) (n : κ → ℝ) {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ (0.1 : ℝ))
    (hrip4 : HasSetRIP (subspaceOrderSum S 4) Φ δ)
    (hs : s ∈ subspaceOrderSum S 2)
    (happrox2 : IsBestApproxSet (subspaceOrderSum S 2) approx2) :
    let e := Matrix.mulVec Φ.transpose (Matrix.mulVec Φ s + n)
    let Ω := vecSupp (approx2 e)
    (∃ T : Finset ι, isSupportOfSubspaceOrderSum S 2 T ∧ Ω ⊆ T) ∧
    l2Norm (restrictVec s Ωᶜ) ≤ (0.2223 : ℝ) * l2Norm s + (2.34 : ℝ) * l2Norm n := by
  intro e Ω
  have hrip2 : HasSetRIP (subspaceOrderSum S 2) Φ δ :=
    ⟨hδ0, fun x hx => hrip4.2 x (subspaceOrderSum_mono (by omega) hx)⟩
  have hδlt1 : δ < 1 := by linarith
  have happrox_mem : approx2 e ∈ subspaceOrderSum S 2 := (happrox2 e).1
  obtain ⟨TΩ, hTΩ, hΩ_sub⟩ := subspaceOrderSum_exists_support happrox_mem
  have hΩsubT : Ω ⊆ TΩ := by
    intro i hi
    have hne : approx2 e i ≠ 0 := (Finset.mem_filter.mp hi).2
    by_contra hnot
    exact hne (hΩ_sub i hnot)
  refine ⟨⟨TΩ, hTΩ, hΩsubT⟩, ?_⟩
  set PiSet := vecSupp s
  obtain ⟨TPi, hTPi, hPi_sub⟩ := subspaceOrderSum_exists_support hs
  have hPisubT : PiSet ⊆ TPi := by
    intro i hi
    have hne : s i ≠ 0 := (Finset.mem_filter.mp hi).2
    by_contra hnot
    exact hne (hPi_sub i hnot)
  have heΩ_eq : approx2 e = restrictVec e Ω := bestApprox_eq_restrict_on_supp happrox2 e
  have hePi_mem : restrictVec e PiSet ∈ subspaceOrderSum S 2 := by
    refine mem_subspaceOrderSum_of_supp_sub hTPi ?_
    intro i hi
    have : i ∉ PiSet := fun h => hi (hPisubT h)
    simp [restrictVec, this]
  have hopt_sq : l2NormSq (e - restrictVec e Ω) ≤ l2NormSq (e - restrictVec e PiSet) := by
    rw [← heΩ_eq]
    have h := pow_le_pow_left₀ (l2Norm_nonneg _) ((happrox2 e).2 (restrictVec e PiSet) hePi_mem) 2
    rwa [l2Norm_sq, l2Norm_sq] at h
  have hsum_ge : ∑ i ∈ PiSet, (e i) ^ 2 ≤ ∑ i ∈ Ω, (e i) ^ 2 := by
    have hdiff : ∀ A : Finset ι,
        l2NormSq (e - restrictVec e A) = l2NormSq e - ∑ i ∈ A, (e i) ^ 2 := by
      intro A
      rw [← l2NormSq_restrict_eq_sum e A]
      unfold l2NormSq
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl ?_
      intro i _
      by_cases hi : i ∈ A <;> simp [restrictVec, hi]
    rw [hdiff Ω, hdiff PiSet] at hopt_sq
    linarith
  have hdiff_ge : l2Norm (restrictVec e (PiSet \ Ω)) ≤ l2Norm (restrictVec e (Ω \ PiSet)) := by
    apply Real.sqrt_le_sqrt
    rw [l2NormSq_restrict_eq_sum, l2NormSq_restrict_eq_sum]
    have h1 : ∑ i ∈ Ω, (e i) ^ 2 = ∑ i ∈ Ω \ PiSet, (e i) ^ 2 + ∑ i ∈ Ω ∩ PiSet, (e i) ^ 2 := by
      have hs := (Finset.sum_sdiff (f := fun i => (e i) ^ 2) (Finset.inter_subset_left (s₁ := Ω) (s₂ := PiSet))).symm
      have heq : Ω \ (Ω ∩ PiSet) = Ω \ PiSet := by
        ext i; simp only [Finset.mem_sdiff, Finset.mem_inter]; tauto
      rwa [heq] at hs
    have h2 : ∑ i ∈ PiSet, (e i) ^ 2 = ∑ i ∈ PiSet \ Ω, (e i) ^ 2 + ∑ i ∈ Ω ∩ PiSet, (e i) ^ 2 := by
      have hs := (Finset.sum_sdiff (f := fun i => (e i) ^ 2) (Finset.inter_subset_right (s₁ := Ω) (s₂ := PiSet))).symm
      have heq : PiSet \ (Ω ∩ PiSet) = PiSet \ Ω := by
        ext i; simp only [Finset.mem_sdiff, Finset.mem_inter]; tauto
      rwa [heq] at hs
    linarith
  have hres_eq : ∀ A : Finset ι,
      l2Norm (restrictVec e A) = l2Norm (Matrix.mulVec (subCols Φ A).transpose
        (Matrix.mulVec Φ s + n)) := by
    intro A
    have hsq : l2NormSq (restrictVec e A) =
        l2NormSq (Matrix.mulVec (subCols Φ A).transpose (Matrix.mulVec Φ s + n)) := by
      rw [l2NormSq_restrict_eq_sum, l2NormSq, ← Finset.sum_attach A]
      refine Finset.sum_congr rfl ?_
      intro i _
      simp [e, subCols, Matrix.mulVec, dotProduct]
    simp [l2Norm, hsq]
  have hupper : l2Norm (restrictVec e (Ω \ PiSet)) ≤ δ * l2Norm s + Real.sqrt (1 + δ) * l2Norm n := by
    rw [hres_eq (Ω \ PiSet), Matrix.mulVec_add]
    have htri := l2Norm_add_le
      (Matrix.mulVec (subCols Φ (Ω \ PiSet)).transpose (Matrix.mulVec Φ s))
      (Matrix.mulVec (subCols Φ (Ω \ PiSet)).transpose n)
    have hcross : l2Norm (Matrix.mulVec (subCols Φ (Ω \ PiSet)).transpose (Matrix.mulVec Φ s)) ≤
        δ * l2Norm s := by
      refine cross_rip_bound Φ (Ω \ PiSet) s hδ0 ?_ ?_
      · intro i hi
        have hnotPi : i ∉ PiSet := (Finset.mem_sdiff.mp hi).2
        simpa [PiSet, vecSupp] using hnotPi
      · intro u hu
        have hu_mem : u ∈ subspaceOrderSum S 2 := by
          refine mem_subspaceOrderSum_of_supp_sub hTΩ ?_
          intro i hi
          exact hu i (fun h => hi (hΩsubT (Finset.mem_sdiff.mp h).1))
        have hadd := hrip4.2 (u + s) (subspaceOrderSum_add hu_mem hs)
        have hsub := hrip4.2 (u - s) (subspaceOrderSum_sub hu_mem hs)
        exact ⟨hadd.1, hadd.2, hsub.1, hsub.2⟩
    have hnoise : l2Norm (Matrix.mulVec (subCols Φ (Ω \ PiSet)).transpose n) ≤
        Real.sqrt (1 + δ) * l2Norm n := by
      have hsub : Ω \ PiSet ⊆ TΩ := Finset.Subset.trans Finset.sdiff_subset hΩsubT
      exact (subCols_rip_bounds Φ (Ω \ PiSet) hδ0 hδlt1
        (subspaceOrderSum_rip_sub hrip2 ⟨TΩ, hTΩ, hsub⟩)).1 n
    linarith
  have hlower : (1 - δ) * l2Norm (restrictVec s Ωᶜ) - δ * l2Norm s -
      Real.sqrt (1 + δ) * l2Norm n ≤ l2Norm (restrictVec e (PiSet \ Ω)) := by
    rw [hres_eq (PiSet \ Ω)]
    have hs_decomp : s = restrictVec s (PiSet \ Ω) + restrictVec s (PiSet ∩ Ω) := by
      funext i
      by_cases h1 : i ∈ PiSet
      · by_cases h2 : i ∈ Ω <;> simp [restrictVec, h1, h2]
      · have hs0 : s i = 0 := by simpa [PiSet, vecSupp] using h1
        simp [restrictVec, h1, hs0]
    have hrest_eq : restrictVec s Ωᶜ = restrictVec s (PiSet \ Ω) := by
      funext i
      by_cases h1 : i ∈ PiSet
      · by_cases h2 : i ∈ Ω <;> simp [restrictVec, h1, h2]
      · have hs0 : s i = 0 := by simpa [PiSet, vecSupp] using h1
        simp [restrictVec, h1, hs0]
    set s1 := restrictVec s (PiSet \ Ω)
    set s2 := restrictVec s (PiSet ∩ Ω)
    have hsum_vec : Matrix.mulVec (subCols Φ (PiSet \ Ω)).transpose (Matrix.mulVec Φ s + n) =
        Matrix.mulVec (subCols Φ (PiSet \ Ω)).transpose (Matrix.mulVec Φ s1) +
        (Matrix.mulVec (subCols Φ (PiSet \ Ω)).transpose (Matrix.mulVec Φ s2) +
         Matrix.mulVec (subCols Φ (PiSet \ Ω)).transpose n) := by
      conv_lhs => rw [hs_decomp]
      simp only [Matrix.mulVec_add, add_assoc]
    rw [hsum_vec, hrest_eq]
    have htri1 := l2Norm_sub_ge_sub
      (Matrix.mulVec (subCols Φ (PiSet \ Ω)).transpose (Matrix.mulVec Φ s1))
      (-(Matrix.mulVec (subCols Φ (PiSet \ Ω)).transpose (Matrix.mulVec Φ s2) +
         Matrix.mulVec (subCols Φ (PiSet \ Ω)).transpose n))
    rw [sub_neg_eq_add, l2Norm_neg] at htri1
    have htri2 := l2Norm_add_le
      (Matrix.mulVec (subCols Φ (PiSet \ Ω)).transpose (Matrix.mulVec Φ s2))
      (Matrix.mulVec (subCols Φ (PiSet \ Ω)).transpose n)
    have hG_eq : Matrix.mulVec (subCols Φ (PiSet \ Ω)).transpose (Matrix.mulVec Φ s1) =
        Matrix.mulVec (gramMat Φ (PiSet \ Ω)) (fun j => s j.1) := by
      have hs1_ext : s1 = extSub (PiSet \ Ω) (fun j => s j.1) := by
        funext i
        by_cases hi : i ∈ PiSet \ Ω <;> simp [s1, restrictVec, extSub, hi]
      rw [hs1_ext, ← mulVec_subCols_eq, gramMat, Matrix.mulVec_mulVec]
    have hsubPi : PiSet \ Ω ⊆ TPi := Finset.Subset.trans Finset.sdiff_subset hPisubT
    have hmain : (1 - δ) * l2Norm s1 ≤
        l2Norm (Matrix.mulVec (subCols Φ (PiSet \ Ω)).transpose (Matrix.mulVec Φ s1)) := by
      rw [hG_eq]
      have h4 := (subCols_rip_bounds Φ (PiSet \ Ω) hδ0 hδlt1
        (subspaceOrderSum_rip_sub hrip2 ⟨TPi, hTPi, hsubPi⟩)).2.2.2.1 (fun j => s j.1)
      have hs1_n : l2Norm (fun j : ↥(PiSet \ Ω) => s j.1) = l2Norm s1 := by
        rw [← extSub_norm (PiSet \ Ω)]
        exact congr_arg l2Norm (by funext i; by_cases hi : i ∈ PiSet \ Ω <;> simp [s1, restrictVec, extSub, hi])
      rwa [hs1_n] at h4
    have hcross2 : l2Norm (Matrix.mulVec (subCols Φ (PiSet \ Ω)).transpose (Matrix.mulVec Φ s2)) ≤
        δ * l2Norm s := by
      have h1 : l2Norm (Matrix.mulVec (subCols Φ (PiSet \ Ω)).transpose (Matrix.mulVec Φ s2)) ≤
          δ * l2Norm s2 := by
        refine cross_rip_bound Φ (PiSet \ Ω) s2 hδ0 ?_ ?_
        · intro i hi
          have hnotΩ : i ∉ Ω := (Finset.mem_sdiff.mp hi).2
          simp [s2, restrictVec, hnotΩ]
        · intro u hu
          have hu_mem : u ∈ subspaceOrderSum S 2 := by
            refine mem_subspaceOrderSum_of_supp_sub hTPi ?_
            intro i hi
            exact hu i (fun h => hi (hsubPi h))
          have hs2_mem : s2 ∈ subspaceOrderSum S 2 := subspaceOrderSum_restrict hs _
          have hadd := hrip4.2 (u + s2) (subspaceOrderSum_add hu_mem hs2_mem)
          have hsub := hrip4.2 (u - s2) (subspaceOrderSum_sub hu_mem hs2_mem)
          exact ⟨hadd.1, hadd.2, hsub.1, hsub.2⟩
      exact le_trans h1 (mul_le_mul_of_nonneg_left (l2Norm_restrict_le s _) hδ0)
    have hnoise2 : l2Norm (Matrix.mulVec (subCols Φ (PiSet \ Ω)).transpose n) ≤
        Real.sqrt (1 + δ) * l2Norm n :=
      (subCols_rip_bounds Φ (PiSet \ Ω) hδ0 hδlt1
        (subspaceOrderSum_rip_sub hrip2 ⟨TPi, hTPi, hsubPi⟩)).1 n
    linarith
  have hsqrt11 : Real.sqrt (1 + δ) ≤ (1.053 : ℝ) := by
    rw [Real.sqrt_le_iff]
    constructor <;> linarith
  have hcomb : (1 - δ) * l2Norm (restrictVec s Ωᶜ) ≤
      2 * δ * l2Norm s + 2 * Real.sqrt (1 + δ) * l2Norm n := by
    linarith
  have h1md : (0.9 : ℝ) ≤ 1 - δ := by linarith
  have hsn : 0 ≤ l2Norm s := l2Norm_nonneg s
  have hnn : 0 ≤ l2Norm n := l2Norm_nonneg n
  have hrn : 0 ≤ l2Norm (restrictVec s Ωᶜ) := l2Norm_nonneg _
  nlinarith

lemma subspace_est_bound {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (S : SubspaceModel ι) (Φ : Matrix κ ι ℝ) (x : ι → ℝ) (n : κ → ℝ)
    (Λ : Finset ι) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ (0.1 : ℝ))
    (hrip4 : HasSetRIP (subspaceOrderSum S 4) Φ δ)
    (hx : inSubspaceModel S x)
    (hΛ : isSupportOfSubspaceOrderSum S 3 Λ)
    (b : ι → ℝ)
    (hb_zero : ∀ j, j ∉ Λ → b j = 0)
    (hb_pinv : ∃ P : Matrix Λ κ ℝ, IsMoorePenrose (subCols Φ Λ) P ∧
      ∀ j (hj : j ∈ Λ), b j = Matrix.mulVec P (Matrix.mulVec Φ x + n) ⟨j, hj⟩) :
    l2Norm (x - b) ≤ (1.112 : ℝ) * l2Norm (restrictVec x Λᶜ) + (1.06 : ℝ) * l2Norm n := by
  have hrip3 : HasSetRIP (subspaceOrderSum S 3) Φ δ :=
    ⟨hδ0, fun z hz => hrip4.2 z (subspaceOrderSum_mono (by omega) hz)⟩
  have hδlt1 : δ < 1 := by linarith
  have hΛ_rip := subspaceOrderSum_rip_sub hrip3 ⟨Λ, hΛ, Finset.Subset.refl Λ⟩
  have hlow : ∀ v : Λ → ℝ, (1 - δ) * l2NormSq v ≤ l2NormSq (Matrix.mulVec (subCols Φ Λ) v) :=
    fun v => (hΛ_rip v).1
  obtain ⟨P, hP, hPb⟩ := hb_pinv
  have hPeq : P = pinvCols Φ Λ :=
    isMoorePenrose_unique hP (pinvCols_isMoorePenrose Φ Λ hδlt1 hlow)
  have hb_eq : b = lsEst Φ Λ (Matrix.mulVec Φ x + n) := by
    funext j
    by_cases hj : j ∈ Λ
    · rw [hPb j hj, hPeq, lsEst, dite_eq_left hj]
    · rw [hb_zero j hj, lsEst, dite_eq_right hj]
  have hdecomp_x : x = restrictVec x Λ + restrictVec x Λᶜ := by
    funext i
    by_cases hi : i ∈ Λ <;> simp [restrictVec, hi]
  have hPA : pinvCols Φ Λ * subCols Φ Λ = 1 := by
    rw [pinvCols, Matrix.mul_assoc]
    exact gramMat_inv_mul Φ Λ hδlt1 hlow
  have herr : x - b = restrictVec x Λᶜ -
      (extSub Λ (Matrix.mulVec (pinvCols Φ Λ) (Matrix.mulVec Φ (restrictVec x Λᶜ))) +
       extSub Λ (Matrix.mulVec (pinvCols Φ Λ) n)) := by
    funext i
    have hxL : restrictVec x Λ = extSub Λ (fun j => x j.1) := by
      funext j
      by_cases hj : j ∈ Λ <;> simp [restrictVec, extSub, hj]
    have hmul : Matrix.mulVec (pinvCols Φ Λ) (Matrix.mulVec Φ x + n) =
        (fun j : Λ => x j.1) +
        Matrix.mulVec (pinvCols Φ Λ) (Matrix.mulVec Φ (restrictVec x Λᶜ)) +
        Matrix.mulVec (pinvCols Φ Λ) n := by
      conv_lhs => rw [hdecomp_x]
      rw [Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_add, hxL, ← mulVec_subCols_eq,
        Matrix.mulVec_mulVec, hPA, Matrix.one_mulVec]
    rw [hb_eq]
    by_cases hi : i ∈ Λ
    · simp only [Pi.sub_apply, Pi.add_apply, lsEst, extSub, hi, ↓reduceDIte, restrictVec,
        Finset.mem_compl, not_true_eq_false, ↓reduceIte, hmul]
      ring
    · simp only [Pi.sub_apply, Pi.add_apply, lsEst, extSub, hi, ↓reduceDIte, restrictVec,
        Finset.mem_compl, not_false_eq_true, ↓reduceIte]
      ring
  have hbounds := subCols_rip_bounds Φ Λ hδ0 hδlt1 hΛ_rip
  have hterm1 : l2Norm (extSub Λ
      (Matrix.mulVec (pinvCols Φ Λ) (Matrix.mulVec Φ (restrictVec x Λᶜ)))) ≤
      (δ / (1 - δ)) * l2Norm (restrictVec x Λᶜ) := by
    rw [extSub_norm]
    have h1 := hbounds.2.2.2.2.1
      (Matrix.mulVec (subCols Φ Λ).transpose (Matrix.mulVec Φ (restrictVec x Λᶜ)))
    change l2Norm (Matrix.mulVec ((gramMat Φ Λ)⁻¹ * (subCols Φ Λ).transpose)
      (Matrix.mulVec Φ (restrictVec x Λᶜ))) ≤ _
    rw [← Matrix.mulVec_mulVec]
    have h2 : l2Norm (Matrix.mulVec (subCols Φ Λ).transpose (Matrix.mulVec Φ (restrictVec x Λᶜ))) ≤
        δ * l2Norm (restrictVec x Λᶜ) := by
      refine cross_rip_bound Φ Λ (restrictVec x Λᶜ) hδ0 ?_ ?_
      · intro i hi; simp [restrictVec, hi]
      · intro u hu
        have hu_mem : u ∈ subspaceOrderSum S 3 := mem_subspaceOrderSum_of_supp_sub hΛ hu
        have hv_mem : restrictVec x Λᶜ ∈ subspaceOrderSum S 1 :=
          subspaceOrderSum_of_single (inSubspaceModel_restrict hx _)
        have hadd := hrip4.2 (u + restrictVec x Λᶜ) (subspaceOrderSum_add hu_mem hv_mem)
        have hsub := hrip4.2 (u - restrictVec x Λᶜ) (subspaceOrderSum_sub hu_mem hv_mem)
        exact ⟨hadd.1, hadd.2, hsub.1, hsub.2⟩
    have h1md : 0 ≤ 1 / (1 - δ) := by
      have : 0 < 1 - δ := by linarith
      positivity
    calc l2Norm (Matrix.mulVec (gramMat Φ Λ)⁻¹
          (Matrix.mulVec (subCols Φ Λ).transpose (Matrix.mulVec Φ (restrictVec x Λᶜ))))
        ≤ (1 / (1 - δ)) * l2Norm (Matrix.mulVec (subCols Φ Λ).transpose
            (Matrix.mulVec Φ (restrictVec x Λᶜ))) := h1
      _ ≤ (1 / (1 - δ)) * (δ * l2Norm (restrictVec x Λᶜ)) := mul_le_mul_of_nonneg_left h2 h1md
      _ = (δ / (1 - δ)) * l2Norm (restrictVec x Λᶜ) := by ring
  have hterm2 : l2Norm (extSub Λ (Matrix.mulVec (pinvCols Φ Λ) n)) ≤
      (1 / Real.sqrt (1 - δ)) * l2Norm n := by
    rw [extSub_norm]
    exact hbounds.2.1 n
  have htri : l2Norm (x - b) ≤ l2Norm (restrictVec x Λᶜ) +
      l2Norm (extSub Λ (Matrix.mulVec (pinvCols Φ Λ) (Matrix.mulVec Φ (restrictVec x Λᶜ)))) +
      l2Norm (extSub Λ (Matrix.mulVec (pinvCols Φ Λ) n)) := by
    rw [herr]
    have h1 := l2Norm_sub_le (restrictVec x Λᶜ)
      (extSub Λ (Matrix.mulVec (pinvCols Φ Λ) (Matrix.mulVec Φ (restrictVec x Λᶜ))) +
       extSub Λ (Matrix.mulVec (pinvCols Φ Λ) n))
    have h2 := l2Norm_add_le
      (extSub Λ (Matrix.mulVec (pinvCols Φ Λ) (Matrix.mulVec Φ (restrictVec x Λᶜ))))
      (extSub Λ (Matrix.mulVec (pinvCols Φ Λ) n))
    linarith
  have hc1 : δ / (1 - δ) ≤ (0.112 : ℝ) := by
    have h1md : 0 < 1 - δ := by linarith
    rw [div_le_iff₀ h1md]; linarith
  have hc2 : 1 / Real.sqrt (1 - δ) ≤ (1.06 : ℝ) := by
    have h1md : 0 < 1 - δ := by linarith
    have hspos : 0 < Real.sqrt (1 - δ) := Real.sqrt_pos.mpr h1md
    rw [div_le_iff₀ hspos]
    have hsq : (0.9 : ℝ) ≤ 1 - δ := by linarith
    have h09 : (1 / (1.06 : ℝ)) ≤ Real.sqrt (1 - δ) := by
      rw [Real.le_sqrt (by norm_num) (le_of_lt h1md)]
      norm_num; linarith
    nlinarith
  have hxn := l2Norm_nonneg (restrictVec x Λᶜ)
  have hnn := l2Norm_nonneg n
  nlinarith

lemma subspace_merge_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Ω : Finset ι) (x xhat : ι → ℝ) :
    let Λ := Ω ∪ vecSupp xhat
    l2Norm (restrictVec x Λᶜ) ≤ l2Norm (restrictVec (x - xhat) Ωᶜ) := by
  intro Λ
  have heq : restrictVec x Λᶜ = restrictVec (x - xhat) Λᶜ := by
    funext i
    by_cases hi : i ∈ Λᶜ
    · have hnot : i ∉ vecSupp xhat := fun h =>
        (Finset.mem_compl.mp hi) (Finset.mem_union_right Ω h)
      have hx0 : xhat i = 0 := by simpa [vecSupp] using hnot
      simp [restrictVec, hi, hx0]
    · simp [restrictVec, hi]
  rw [heq]
  refine l2Norm_restrict_mono (x - xhat) ?_
  intro i hi
  exact Finset.mem_compl.mpr (fun h => (Finset.mem_compl.mp hi) (Finset.mem_union_left _ h))

lemma subspace_prune_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : SubspaceModel ι) (approx1 : (ι → ℝ) → (ι → ℝ))
    (x b : ι → ℝ)
    (hx : inSubspaceModel S x)
    (happrox1 : IsBestApproxSet {z | inSubspaceModel S z} approx1) :
    l2Norm (x - approx1 b) ≤ 2 * l2Norm (x - b) := by
  have hle : l2Norm (b - approx1 b) ≤ l2Norm (b - x) := (happrox1 b).2 x hx
  have htri : l2Norm (x - approx1 b) ≤ l2Norm (x - b) + l2Norm (b - approx1 b) := by
    have : x - approx1 b = (x - b) + (b - approx1 b) := by abel
    rw [this]; exact l2Norm_add_le _ _
  rw [l2Norm_sub_comm b x] at hle
  linarith

-- General Theorem 4 for arbitrary SubspaceModel (used for Theorem 4 and Theorem 6)
lemma subspace_cosamp_recovery {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (S : SubspaceModel ι) (approx1 approx2 : (ι → ℝ) → (ι → ℝ))
    (Φ : Matrix κ ι ℝ) (x : ι → ℝ) (n : κ → ℝ) (xhat : ℕ → (ι → ℝ)) {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ (0.1 : ℝ))
    (hrip4 : HasSetRIP (subspaceOrderSum S 4) Φ δ)
    (hx : inSubspaceModel S x)
    (happrox1 : IsBestApproxSet {z | inSubspaceModel S z} approx1)
    (happrox2 : IsBestApproxSet (subspaceOrderSum S 2) approx2)
    (halg : IsSubspaceCoSaMP S approx1 approx2 Φ (Matrix.mulVec Φ x + n) xhat) :
    ∀ i : ℕ, l2Norm (x - xhat i) ≤ (2 : ℝ) ^ (-(i : ℤ)) * l2Norm x + 15 * l2Norm n := by
  have hxhat_mem : ∀ i : ℕ, inSubspaceModel S (xhat i) := by
    intro i
    cases i with
    | zero => rw [halg.1]; exact inSubspaceModel_zero S
    | succ k =>
        obtain ⟨b, _, _, hxeq⟩ := halg.2 k
        rw [hxeq]
        exact (happrox1 b).1
  intro i
  induction i with
  | zero =>
      rw [halg.1]
      simp only [sub_zero, Nat.cast_zero, neg_zero, zpow_zero, one_mul]
      linarith [l2Norm_nonneg n]
  | succ k ih =>
      obtain ⟨b, hb_zero, hb_pinv, hxeq⟩ := halg.2 k
      set s := x - xhat k
      have hs_mem : s ∈ subspaceOrderSum S 2 :=
        subspaceOrderSum_sub (subspaceOrderSum_of_single hx) (subspaceOrderSum_of_single (hxhat_mem k))
      set d := Matrix.mulVec Φ x + n - Matrix.mulVec Φ (xhat k)
      have hd_eq : d = Matrix.mulVec Φ s + n := by
        simp only [d, s, Matrix.mulVec_sub]; abel
      set e := Matrix.mulVec Φ.transpose d
      have he_eq : e = Matrix.mulVec Φ.transpose (Matrix.mulVec Φ s + n) := by
        simp only [e, hd_eq]
      set Ω := vecSupp (approx2 e)
      set T := Ω ∪ vecSupp (xhat k)
      have hid := subspace_id_bound S approx2 Φ s n hδ0 hδ1 hrip4 hs_mem happrox2
      rw [← he_eq] at hid
      obtain ⟨TΩ, ⟨fΩ, hfΩ, hTΩ_eq⟩, hΩsub⟩ := hid.1
      have hid_bound : l2Norm (restrictVec s Ωᶜ) ≤ (0.2223 : ℝ) * l2Norm s + (2.34 : ℝ) * l2Norm n :=
        hid.2
      obtain ⟨Txh, hTxh, hxh_supp⟩ := hxhat_mem k
      have hxh_sub : vecSupp (xhat k) ⊆ Txh := by
        intro j hj
        have hne : xhat k j ≠ 0 := (Finset.mem_filter.mp hj).2
        by_contra hnot
        exact hne (hxh_supp j hnot)
      set Λ := TΩ ∪ Txh
      have hΛ_supp : isSupportOfSubspaceOrderSum S 3 Λ := by
        refine ⟨fun r : Fin 3 => if hr : r.1 < 2 then fΩ ⟨r.1, hr⟩ else Txh, ?_, ?_⟩
        · intro r
          by_cases hr : r.1 < 2
          · simp [hr, hfΩ]
          · simp [hr, hTxh]
        · ext j
          simp only [Λ, hTΩ_eq, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and]
          constructor
          · rintro (⟨l, hl⟩ | hj)
            · exact ⟨⟨l.1, by omega⟩, by simp [l.2, hl]⟩
            · exact ⟨⟨2, by omega⟩, by simp [hj]⟩
          · rintro ⟨r, hr⟩
            by_cases hlt : r.1 < 2
            · left; exact ⟨⟨r.1, hlt⟩, by simpa [hlt] using hr⟩
            · right; simpa [hlt] using hr
      have hT_sub_Λ : T ⊆ Λ := Finset.union_subset_union hΩsub hxh_sub
      -- Note that b restricted to T equals lsEst Φ Λ y restricted to T, and b vanishes on Λ \ T
      -- Actually Lemma 5 applies directly to T if we extend T to Λ, since support of lsEst on T
      -- equals T; here use subspace_est_bound directly on Λ! Wait: b|_T = Φ_T† y, not Φ_Λ† y!
      -- Even simpler: prove subspace_est_bound for ANY T ⊆ Λ with isSupportOfSubspaceOrderSum S 3 Λ!
      have hT_rip : ∀ v : T → ℝ,
          (1 - δ) * l2NormSq v ≤ l2NormSq (Matrix.mulVec (subCols Φ T) v) ∧
          l2NormSq (Matrix.mulVec (subCols Φ T) v) ≤ (1 + δ) * l2NormSq v :=
        subspaceOrderSum_rip_sub
          ⟨hδ0, fun z hz => hrip4.2 z (subspaceOrderSum_mono (by omega) hz)⟩
          ⟨Λ, hΛ_supp, hT_sub_Λ⟩
      have hδlt1 : δ < 1 := by linarith
      have hlowT : ∀ v : T → ℝ, (1 - δ) * l2NormSq v ≤ l2NormSq (Matrix.mulVec (subCols Φ T) v) :=
        fun v => (hT_rip v).1
      obtain ⟨P, hP, hPb⟩ := hb_pinv
      have hPeq : P = pinvCols Φ T :=
        isMoorePenrose_unique hP (pinvCols_isMoorePenrose Φ T hδlt1 hlowT)
      have hb_eq : b = lsEst Φ T (Matrix.mulVec Φ x + n) := by
        funext j
        by_cases hj : j ∈ T
        · rw [hPb j hj, hPeq, lsEst, dite_eq_left hj]
        · rw [hb_zero j hj, lsEst, dite_eq_right hj]
      have hdecomp_x : x = restrictVec x T + restrictVec x Tᶜ := by
        funext j; by_cases hj : j ∈ T <;> simp [restrictVec, hj]
      have hPA : pinvCols Φ T * subCols Φ T = 1 := by
        rw [pinvCols, Matrix.mul_assoc]
        exact gramMat_inv_mul Φ T hδlt1 hlowT
      have herr : x - b = restrictVec x Tᶜ -
          (extSub T (Matrix.mulVec (pinvCols Φ T) (Matrix.mulVec Φ (restrictVec x Tᶜ))) +
           extSub T (Matrix.mulVec (pinvCols Φ T) n)) := by
        funext j
        have hxT : restrictVec x T = extSub T (fun q => x q.1) := by
          funext q; by_cases hq : q ∈ T <;> simp [restrictVec, extSub, hq]
        have hmul : Matrix.mulVec (pinvCols Φ T) (Matrix.mulVec Φ x + n) =
            (fun q : T => x q.1) +
            Matrix.mulVec (pinvCols Φ T) (Matrix.mulVec Φ (restrictVec x Tᶜ)) +
            Matrix.mulVec (pinvCols Φ T) n := by
          conv_lhs => rw [hdecomp_x]
          rw [Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_add, hxT, ← mulVec_subCols_eq,
            Matrix.mulVec_mulVec, hPA, Matrix.one_mulVec]
        rw [hb_eq]
        by_cases hj : j ∈ T
        · simp only [Pi.sub_apply, Pi.add_apply, lsEst, extSub, hj, ↓reduceDIte, restrictVec,
            Finset.mem_compl, not_true_eq_false, ↓reduceIte, hmul]
          ring
        · simp only [Pi.sub_apply, Pi.add_apply, lsEst, extSub, hj, ↓reduceDIte, restrictVec,
            Finset.mem_compl, not_false_eq_true, ↓reduceIte]
          ring
      have hboundsT := subCols_rip_bounds Φ T hδ0 hδlt1 hT_rip
      have hterm1 : l2Norm (extSub T
          (Matrix.mulVec (pinvCols Φ T) (Matrix.mulVec Φ (restrictVec x Tᶜ)))) ≤
          (δ / (1 - δ)) * l2Norm (restrictVec x Tᶜ) := by
        rw [extSub_norm]
        have h1 := hboundsT.2.2.2.2.1
          (Matrix.mulVec (subCols Φ T).transpose (Matrix.mulVec Φ (restrictVec x Tᶜ)))
        change l2Norm (Matrix.mulVec ((gramMat Φ T)⁻¹ * (subCols Φ T).transpose)
          (Matrix.mulVec Φ (restrictVec x Tᶜ))) ≤ _
        rw [← Matrix.mulVec_mulVec]
        have h2 : l2Norm (Matrix.mulVec (subCols Φ T).transpose (Matrix.mulVec Φ (restrictVec x Tᶜ))) ≤
            δ * l2Norm (restrictVec x Tᶜ) := by
          refine cross_rip_bound Φ T (restrictVec x Tᶜ) hδ0 ?_ ?_
          · intro j hj; simp [restrictVec, hj]
          · intro u hu
            have hu_mem : u ∈ subspaceOrderSum S 3 :=
              mem_subspaceOrderSum_of_supp_sub hΛ_supp (fun j hj => hu j (fun h => hj (hT_sub_Λ h)))
            have hv_mem : restrictVec x Tᶜ ∈ subspaceOrderSum S 1 :=
              subspaceOrderSum_of_single (inSubspaceModel_restrict hx _)
            have hadd := hrip4.2 (u + restrictVec x Tᶜ) (subspaceOrderSum_add hu_mem hv_mem)
            have hsub := hrip4.2 (u - restrictVec x Tᶜ) (subspaceOrderSum_sub hu_mem hv_mem)
            exact ⟨hadd.1, hadd.2, hsub.1, hsub.2⟩
        have h1md : 0 ≤ 1 / (1 - δ) := by
          have : 0 < 1 - δ := by linarith
          positivity
        calc l2Norm (Matrix.mulVec (gramMat Φ T)⁻¹
              (Matrix.mulVec (subCols Φ T).transpose (Matrix.mulVec Φ (restrictVec x Tᶜ))))
            ≤ (1 / (1 - δ)) * l2Norm (Matrix.mulVec (subCols Φ T).transpose
                (Matrix.mulVec Φ (restrictVec x Tᶜ))) := h1
          _ ≤ (1 / (1 - δ)) * (δ * l2Norm (restrictVec x Tᶜ)) := mul_le_mul_of_nonneg_left h2 h1md
          _ = (δ / (1 - δ)) * l2Norm (restrictVec x Tᶜ) := by ring
      have hterm2 : l2Norm (extSub T (Matrix.mulVec (pinvCols Φ T) n)) ≤
          (1 / Real.sqrt (1 - δ)) * l2Norm n := by
        rw [extSub_norm]; exact hboundsT.2.1 n
      have htri : l2Norm (x - b) ≤ l2Norm (restrictVec x Tᶜ) +
          l2Norm (extSub T (Matrix.mulVec (pinvCols Φ T) (Matrix.mulVec Φ (restrictVec x Tᶜ)))) +
          l2Norm (extSub T (Matrix.mulVec (pinvCols Φ T) n)) := by
        rw [herr]
        have h1 := l2Norm_sub_le (restrictVec x Tᶜ)
          (extSub T (Matrix.mulVec (pinvCols Φ T) (Matrix.mulVec Φ (restrictVec x Tᶜ))) +
           extSub T (Matrix.mulVec (pinvCols Φ T) n))
        have h2 := l2Norm_add_le
          (extSub T (Matrix.mulVec (pinvCols Φ T) (Matrix.mulVec Φ (restrictVec x Tᶜ))))
          (extSub T (Matrix.mulVec (pinvCols Φ T) n))
        linarith
      have hc1 : δ / (1 - δ) ≤ (0.112 : ℝ) := by
        have h1md : 0 < 1 - δ := by linarith
        rw [div_le_iff₀ h1md]; linarith
      have hc2 : 1 / Real.sqrt (1 - δ) ≤ (1.06 : ℝ) := by
        have h1md : 0 < 1 - δ := by linarith
        have hspos : 0 < Real.sqrt (1 - δ) := Real.sqrt_pos.mpr h1md
        rw [div_le_iff₀ hspos]
        have h09 : (1 / (1.06 : ℝ)) ≤ Real.sqrt (1 - δ) := by
          rw [Real.le_sqrt (by norm_num) (le_of_lt h1md)]
          norm_num; linarith
        nlinarith
      have hest_bound : l2Norm (x - b) ≤ (1.112 : ℝ) * l2Norm (restrictVec x Tᶜ) +
          (1.06 : ℝ) * l2Norm n := by
        nlinarith [l2Norm_nonneg (restrictVec x Tᶜ), l2Norm_nonneg n]
      have hmerge_bound : l2Norm (restrictVec x Tᶜ) ≤ l2Norm (restrictVec s Ωᶜ) :=
        subspace_merge_bound Ω x (xhat k)
      have hprune_bound : l2Norm (x - xhat (k + 1)) ≤ 2 * l2Norm (x - b) := by
        rw [hxeq]
        exact subspace_prune_bound S approx1 x b hx happrox1
      have hstep : l2Norm (x - xhat (k + 1)) ≤ (0.5 : ℝ) * l2Norm s + (7.5 : ℝ) * l2Norm n := by
        nlinarith [l2Norm_nonneg s, l2Norm_nonneg n]
      have hpow : (2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) = (0.5 : ℝ) * (2 : ℝ) ^ (-(k : ℤ)) := by
        have : -((k + 1 : ℕ) : ℤ) = (-1 : ℤ) + (-(k : ℤ)) := by omega
        rw [this, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
        norm_num
      rw [hpow]
      linarith

-- Helper for modelSeminorm achieving the exact bound
lemma modelSeminorm_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : StructuredModel ι) (approx : (ι → ℝ) → ℕ → (ι → ℝ))
    {s : ℝ} {x : ι → ℝ} (hx : IsStructuredCompressible M approx s x) :
    0 ≤ modelSeminorm M approx s x ∧
    ∀ K : ℕ, 1 ≤ K → K ≤ Fintype.card ι →
      modelError M approx K x ≤ modelSeminorm M approx s x * (K : ℝ) ^ (-s) := by
  let A : Set ℝ := {G : ℝ | 0 ≤ G ∧ ∀ K : ℕ, 1 ≤ K → K ≤ Fintype.card ι →
    modelError M approx K x ≤ G * (K : ℝ) ^ (-s)}
  have hAne : A.Nonempty := hx
  have hAbdd : BddBelow A := ⟨0, fun G hG => hG.1⟩
  refine ⟨le_csInf hAne (fun G hG => hG.1), ?_⟩
  intro K hK1 hKN
  have hKpos : (0 : ℝ) < (K : ℝ) ^ (-s) := Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by omega)) _
  have hle : modelError M approx K x / (K : ℝ) ^ (-s) ≤ sInf A := by
    refine le_csInf hAne ?_
    intro G hG
    exact (div_le_iff₀ hKpos).mpr (hG.2 K hK1 hKN)
  exact (div_le_iff₀ hKpos).mp hle

-- =========================================================================
-- Binary tree counting via Mathlib's Catalan numbers
-- =========================================================================

inductive BinShape : Type
  | empty : BinShape
  | node : BinShape → BinShape → BinShape

def BinShape.size : BinShape → ℕ
  | .empty => 0
  | .node l r => 1 + l.size + r.size

def shapesOfSize : ℕ → List BinShape
  | 0 => [.empty]
  | n + 1 =>
      (List.range (n + 1)).attach.flatMap fun i =>
        (shapesOfSize i.1).flatMap fun l =>
          (shapesOfSize (n - i.1)).map fun r => BinShape.node l r
termination_by n => n
decreasing_by
  · simp_wf
  · have := List.mem_range.mp i.2; omega

lemma mem_shapesOfSize_iff (n : ℕ) (t : BinShape) : t ∈ shapesOfSize n ↔ t.size = n := by
  induction n using Nat.strong_induction_on generalizing t with
  | ind n ih =>
      cases n with
      | zero =>
          cases t with
          | empty => simp [shapesOfSize, BinShape.size]
          | node l r => simp [shapesOfSize, BinShape.size]
      | succ k =>
          cases t with
          | empty => simp [shapesOfSize, BinShape.size]
          | node l r =>
              simp only [shapesOfSize, List.mem_flatMap, List.mem_attach, true_and,
                List.mem_map, BinShape.node.injEq, BinShape.size]
              constructor
              · rintro ⟨⟨i, hi⟩, l', hl', r', hr', rfl, rfl⟩
                have hilt : i < k + 1 := List.mem_range.mp hi
                have hl := (ih i (by omega) l').mp hl'
                have hr := (ih (k - i) (by omega) r').mp hr'
                omega
              · intro hsz
                refine ⟨⟨l.size, List.mem_range.mpr (by omega)⟩,
                  l, (ih l.size (by omega) l).mpr rfl,
                  r, (ih (k - l.size) (by omega) r).mpr (by omega), rfl, rfl⟩

lemma length_shapesOfSize (n : ℕ) : (shapesOfSize n).length = catalan n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      cases n with
      | zero => simp [shapesOfSize, catalan_zero]
      | succ k =>
          rw [shapesOfSize, catalan_succ]
          rw [List.length_flatMap]
          have hsum : (List.map (fun i : {x // x ∈ List.range (k + 1)} =>
              ((shapesOfSize i.1).flatMap fun l =>
                (shapesOfSize (k - i.1)).map fun r => BinShape.node l r).length)
              (List.range (k + 1)).attach).sum =
              ∑ i : Fin (k + 1), catalan i.1 * catalan (k - i.1) := by
            have h1 : ∀ i : {x // x ∈ List.range (k + 1)},
                ((shapesOfSize i.1).flatMap fun l =>
                  (shapesOfSize (k - i.1)).map fun r => BinShape.node l r).length =
                catalan i.1 * catalan (k - i.1) := by
              intro i
              have hi : i.1 < k + 1 := List.mem_range.mp i.2
              rw [List.length_flatMap]
              have hlen : ∀ l, ((shapesOfSize (k - i.1)).map fun r => BinShape.node l r).length =
                  catalan (k - i.1) := fun l => by
                rw [List.length_map, ih (k - i.1) (by omega)]
              simp [hlen, ih i.1 (by omega)]
            simp_rw [h1]
            let g : ℕ → ℕ := fun i => catalan i * catalan (k - i)
            have hmap : ∀ (l : List ℕ), l.attach.map (fun i => g i.1) = l.map g := by
              intro l
              induction l with
              | nil => rfl
              | cons a as ih =>
                  simp only [List.attach_cons, List.map_cons, List.map_map]
                  congr 1
            change ((List.range (k + 1)).attach.map (fun i => g i.1)).sum =
              ∑ i : Fin (k + 1), g i.1
            rw [hmap]
            have hrange : List.range (k + 1) = List.ofFn (fun i : Fin (k + 1) => i.1) := by
              apply List.ext_getElem (by simp)
              intro i hi1 hi2
              rw [List.getElem_range, List.getElem_ofFn]
            rw [hrange, List.map_ofFn, List.sum_ofFn]
            rfl
          rw [hsum]

def extractShape {N : ℕ} (S : Finset (Fin N)) (r fuel : ℕ) : BinShape :=
  match fuel with
  | 0 => .empty
  | f + 1 =>
      if h : r < N then
        if (⟨r, h⟩ : Fin N) ∈ S then
          .node (extractShape S (2 * r + 1) f) (extractShape S (2 * r + 2) f)
        else .empty
      else .empty

/-- Binary tree shape helper removed drafts -/
def followPath : ℕ → List Bool → ℕ
  | r, [] => r
  | r, false :: ps => followPath (2 * r + 1) ps
  | r, true :: ps => followPath (2 * r + 2) ps

def shapeHasPath : BinShape → List Bool → Prop
  | .empty, _ => False
  | .node _ _, [] => True
  | .node l _, false :: ps => shapeHasPath l ps
  | .node _ r, true :: ps => shapeHasPath r ps

lemma followPath_ge : ∀ (p : List Bool) (r : ℕ), r ≤ followPath r p
  | [], r => le_refl r
  | false :: ps, r => le_trans (by omega) (followPath_ge ps (2 * r + 1))
  | true :: ps, r => le_trans (by omega) (followPath_ge ps (2 * r + 2))

lemma followPath_append (q1 q2 : List Bool) (r : ℕ) :
    followPath r (q1 ++ q2) = followPath (followPath r q1) q2 := by
  induction q1 generalizing r with
  | nil => rfl
  | cons c cs ihc =>
      cases c <;> simp [followPath, ihc]

lemma exists_path_from_zero : ∀ k : ℕ, ∃ p : List Bool, p.length ≤ k ∧ followPath 0 p = k := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
      by_cases hk : k = 0
      · exact ⟨[], by simp [followPath, hk]⟩
      · have hpar : (k - 1) / 2 < k := by omega
        obtain ⟨p, hlen, hp⟩ := ih ((k - 1) / 2) hpar
        have hstep : ∃ b : Bool, followPath (followPath 0 p) [b] = k := by
          rw [hp]
          by_cases hodd : k % 2 = 1
          · exact ⟨false, by simp [followPath]; omega⟩
          · exact ⟨true, by simp [followPath]; omega⟩
        obtain ⟨b, hb⟩ := hstep
        refine ⟨p ++ [b], by simp; omega, ?_⟩
        rw [followPath_append, hb]

lemma followPath_anc_mem {N : ℕ} {S : Finset (Fin N)} (hS : isRootedTree S) :
    ∀ (q : List Bool) (a : ℕ) (hq : followPath a q < N),
      (⟨followPath a q, hq⟩ : Fin N) ∈ S →
      ∃ ha : a < N, (⟨a, ha⟩ : Fin N) ∈ S := by
  intro q
  induction q with
  | nil => intro a hq hmem; exact ⟨hq, hmem⟩
  | cons c cs ihc =>
      intro a hq hmem
      cases c
      · obtain ⟨h1, hm1⟩ := ihc (2 * a + 1) hq hmem
        have hp := hS ⟨2 * a + 1, h1⟩ hm1 (by dsimp; omega)
        have hval : (⟨(2 * a + 1 - 1) / 2, by omega⟩ : Fin N) = ⟨a, by omega⟩ := by
          apply Fin.ext; dsimp; omega
        exact ⟨by omega, by rwa [hval] at hp⟩
      · obtain ⟨h1, hm1⟩ := ihc (2 * a + 2) hq hmem
        have hp := hS ⟨2 * a + 2, h1⟩ hm1 (by dsimp; omega)
        have hval : (⟨(2 * a + 2 - 1) / 2, by omega⟩ : Fin N) = ⟨a, by omega⟩ := by
          apply Fin.ext; dsimp; omega
        exact ⟨by omega, by rwa [hval] at hp⟩

lemma followPath_lr_disj (q1 q2 : List Bool) (a : ℕ) :
    followPath (2 * a + 1) q1 ≠ followPath (2 * a + 2) q2 := by
  have hshift : ∀ (q : List Bool) (x : ℕ),
      2 ^ q.length * (x + 1) ≤ followPath x q + 1 ∧
      followPath x q + 1 < 2 ^ q.length * (x + 2) := by
    intro q
    induction q with
    | nil => intro x; simp [followPath]
    | cons b bs ihb =>
        intro x
        cases b
        · have h := ihb (2 * x + 1)
          simp only [followPath, List.length_cons, pow_succ]
          constructor <;> nlinarith
        · have h := ihb (2 * x + 2)
          simp only [followPath, List.length_cons, pow_succ]
          constructor <;> nlinarith
  have hL := hshift q1 (2 * a + 1)
  have hR := hshift q2 (2 * a + 2)
  intro heq
  rw [heq] at hL
  set m1 := q1.length
  set m2 := q2.length
  set v := followPath (2 * a + 2) q2 + 1
  by_cases hle : m1 ≤ m2
  · rcases eq_or_lt_of_le hle with hEq | hLt
    · rw [hEq] at hL; nlinarith
    · have hpow : 2 * 2 ^ m1 ≤ 2 ^ m2 := by
        have : 2 ^ (m1 + 1) ≤ 2 ^ m2 := Nat.pow_le_pow_right (by omega) hLt
        simpa [pow_succ, mul_comm] using this
      nlinarith
  · have hLt : m2 < m1 := by omega
    have hpow : 2 * 2 ^ m2 ≤ 2 ^ m1 := by
      have : 2 ^ (m2 + 1) ≤ 2 ^ m1 := Nat.pow_le_pow_right (by omega) hLt
      simpa [pow_succ, mul_comm] using this
    nlinarith

lemma extractShape_hasPath_iff_rooted {N : ℕ} {S : Finset (Fin N)} (hS : isRootedTree S) :
    ∀ (fuel r : ℕ) (p : List Bool), p.length < fuel →
      (shapeHasPath (extractShape S r fuel) p ↔
        ∃ h : followPath r p < N, (⟨followPath r p, h⟩ : Fin N) ∈ S) := by
  intro fuel
  induction fuel with
  | zero => intro _ _ hp; omega
  | succ f ih =>
      intro r p hp
      cases p with
      | nil =>
          simp only [extractShape, followPath]
          by_cases hr : r < N
          · by_cases hmem : (⟨r, hr⟩ : Fin N) ∈ S <;> simp [hr, hmem, shapeHasPath]
          · simp [hr, shapeHasPath]
      | cons b ps =>
          have hps : ps.length < f := by simp at hp; omega
          simp only [extractShape]
          by_cases hr : r < N
          · by_cases hmem : (⟨r, hr⟩ : Fin N) ∈ S
            · cases b
              · simp only [hr, ↓reduceDIte, hmem, ↓reduceIte, shapeHasPath, followPath]
                exact ih (2 * r + 1) ps hps
              · simp only [hr, ↓reduceDIte, hmem, ↓reduceIte, shapeHasPath, followPath]
                exact ih (2 * r + 2) ps hps
            · simp only [hr, ↓reduceDIte, hmem, ↓reduceIte, shapeHasPath, false_iff, not_exists]
              intro hlt hsm
              obtain ⟨_, hm⟩ := followPath_anc_mem hS (b :: ps) r hlt hsm
              exact hmem hm
          · simp only [hr, ↓reduceDIte, shapeHasPath, false_iff, not_exists]
            intro hlt
            have hge := followPath_ge (b :: ps) r
            omega

lemma extractShape_size {N : ℕ} {S : Finset (Fin N)} (hS : isRootedTree S) :
    ∀ (fuel r : ℕ),
      (extractShape S r fuel).size =
        letI := Classical.propDecidable
        (S.filter (fun k : Fin N => ∃ p : List Bool, p.length < fuel ∧ followPath r p = k.1)).card := by
  classical
  intro fuel
  induction fuel with
  | zero =>
      intro r
      simp [extractShape, BinShape.size]
  | succ f ih =>
      intro r
      simp only [extractShape]
      by_cases hr : r < N
      · by_cases hmem : (⟨r, hr⟩ : Fin N) ∈ S
        · simp only [hr, ↓reduceDIte, hmem, ↓reduceIte, BinShape.size]
          rw [ih (2 * r + 1), ih (2 * r + 2)]
          set A := S.filter (fun k : Fin N => ∃ p : List Bool, p.length < f ∧ followPath (2 * r + 1) p = k.1)
          set B := S.filter (fun k : Fin N => ∃ p : List Bool, p.length < f ∧ followPath (2 * r + 2) p = k.1)
          set C := S.filter (fun k : Fin N => ∃ p : List Bool, p.length < f + 1 ∧ followPath r p = k.1)
          have hAB : Disjoint A B := by
            rw [Finset.disjoint_left]
            intro k hkA hkB
            obtain ⟨p1, _, h1⟩ := (Finset.mem_filter.mp hkA).2
            obtain ⟨p2, _, h2⟩ := (Finset.mem_filter.mp hkB).2
            exact followPath_lr_disj p1 p2 r (h1.trans h2.symm)
          have hr_not_AB : (⟨r, hr⟩ : Fin N) ∉ A ∪ B := by
            intro h
            rcases Finset.mem_union.mp h with hA | hB
            · obtain ⟨p1, _, h1⟩ := (Finset.mem_filter.mp hA).2
              have := followPath_ge p1 (2 * r + 1)
              dsimp at h1; omega
            · obtain ⟨p2, _, h2⟩ := (Finset.mem_filter.mp hB).2
              have := followPath_ge p2 (2 * r + 2)
              dsimp at h2; omega
          have hCeq : C = insert (⟨r, hr⟩ : Fin N) (A ∪ B) := by
            ext k
            simp only [C, A, B, Finset.mem_filter, Finset.mem_insert, Finset.mem_union]
            constructor
            · rintro ⟨hkS, p, hp, hfp⟩
              cases p with
              | nil => left; exact Fin.ext hfp.symm
              | cons b ps =>
                  right
                  have hps : ps.length < f := by simp at hp; omega
                  cases b
                  · left; exact ⟨hkS, ps, hps, hfp⟩
                  · right; exact ⟨hkS, ps, hps, hfp⟩
            · rintro (rfl | ⟨hkS, ps, hps, hfp⟩ | ⟨hkS, ps, hps, hfp⟩)
              · exact ⟨hmem, [], by simp, rfl⟩
              · exact ⟨hkS, false :: ps, by simp; omega, hfp⟩
              · exact ⟨hkS, true :: ps, by simp; omega, hfp⟩
          rw [hCeq, Finset.card_insert_of_notMem hr_not_AB, Finset.card_union_of_disjoint hAB]
          omega
        · simp only [hr, ↓reduceDIte, hmem, ↓reduceIte, BinShape.size]
          symm
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro k hkS ⟨p, _, hfp⟩
          have hlt : followPath r p < N := by rw [hfp]; exact k.2
          have hkm : (⟨followPath r p, hlt⟩ : Fin N) ∈ S := by
            have : (⟨followPath r p, hlt⟩ : Fin N) = k := Fin.ext hfp
            rwa [this]
          obtain ⟨_, hm⟩ := followPath_anc_mem hS p r hlt hkm
          exact hmem hm
      · simp only [hr, ↓reduceDIte, BinShape.size]
        symm
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro k _ ⟨p, _, hfp⟩
        have hge := followPath_ge p r
        have hklt := k.2
        omega

lemma treeSubtreeCount_le_catalan (N K : ℕ) : treeSubtreeCount N K ≤ catalan K := by
  classical
  let trees := ((Finset.univ : Finset (Fin N)).powersetCard K).filter isRootedTree
  let targets := (shapesOfSize K).toFinset
  have hmaps : ∀ S ∈ trees, extractShape S 0 (N + 1) ∈ targets := by
    intro S hS
    have hcard : S.card = K := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS).1).2
    have hrt : isRootedTree S := (Finset.mem_filter.mp hS).2
    simp only [targets, List.mem_toFinset, mem_shapesOfSize_iff]
    rw [extractShape_size hrt (N + 1) 0]
    have hfilt : S.filter (fun k : Fin N =>
        ∃ p : List Bool, p.length < N + 1 ∧ followPath 0 p = k.1) = S := by
      refine Finset.filter_true_of_mem ?_
      intro k _
      obtain ⟨p, hlen, hp⟩ := exists_path_from_zero k.1
      exact ⟨p, by omega, hp⟩
    rw [hfilt, hcard]
  have hinj : Set.InjOn (fun S : Finset (Fin N) => extractShape S 0 (N + 1)) (trees : Set (Finset (Fin N))) := by
    intro S1 hS1 S2 hS2 heq
    have hrt1 : isRootedTree S1 := (Finset.mem_filter.mp hS1).2
    have hrt2 : isRootedTree S2 := (Finset.mem_filter.mp hS2).2
    ext k
    obtain ⟨p, hlen, hp⟩ := exists_path_from_zero k.1
    have h1 := extractShape_hasPath_iff_rooted hrt1 (N + 1) 0 p (by omega)
    have h2 := extractShape_hasPath_iff_rooted hrt2 (N + 1) 0 p (by omega)
    have heq' : extractShape S1 0 (N + 1) = extractShape S2 0 (N + 1) := heq
    have hiff : (∃ h : followPath 0 p < N, (⟨followPath 0 p, h⟩ : Fin N) ∈ S1) ↔
        (∃ h : followPath 0 p < N, (⟨followPath 0 p, h⟩ : Fin N) ∈ S2) := by
      rw [← h1, heq', h2]
    constructor
    · intro hk1
      have hlt : followPath 0 p < N := by rw [hp]; exact k.2
      have hmem1 : (⟨followPath 0 p, hlt⟩ : Fin N) ∈ S1 := by
        have : (⟨followPath 0 p, hlt⟩ : Fin N) = k := Fin.ext hp
        rwa [this]
      obtain ⟨hlt2, hmem2⟩ := hiff.mp ⟨hlt, hmem1⟩
      have : (⟨followPath 0 p, hlt2⟩ : Fin N) = k := Fin.ext hp
      rwa [← this]
    · intro hk2
      have hlt : followPath 0 p < N := by rw [hp]; exact k.2
      have hmem2 : (⟨followPath 0 p, hlt⟩ : Fin N) ∈ S2 := by
        have : (⟨followPath 0 p, hlt⟩ : Fin N) = k := Fin.ext hp
        rwa [this]
      obtain ⟨hlt1, hmem1⟩ := hiff.mpr ⟨hlt, hmem2⟩
      have : (⟨followPath 0 p, hlt1⟩ : Fin N) = k := Fin.ext hp
      rwa [← this]
  calc treeSubtreeCount N K = trees.card := by
        unfold treeSubtreeCount
        congr 1
    _ ≤ targets.card := Finset.card_le_card_of_injOn _ hmaps hinj
    _ ≤ (shapesOfSize K).length := List.toFinset_card_le _
    _ = catalan K := length_shapesOfSize K

lemma treeSubtreeCount_bounds (N K : ℕ) (hK : 1 ≤ K) :
    ((K : ℝ) ≥ Real.logb 2 (N : ℝ) →
      (treeSubtreeCount N K : ℝ) ≤ (4 : ℝ) ^ (K + 4) / ((K : ℝ) * (Real.exp 1) ^ 2)) ∧
    ((K : ℝ) < Real.logb 2 (N : ℝ) →
      (treeSubtreeCount N K : ℝ) ≤ (2 * Real.exp 1) ^ K / ((K : ℝ) + 1)) := by
  have hcat : (treeSubtreeCount N K : ℝ) ≤ (4 : ℝ) ^ K / ((K : ℝ) + 1) := by
    have h1 : treeSubtreeCount N K ≤ catalan K := treeSubtreeCount_le_catalan N K
    have h2 : (K + 1) * catalan K = (2 * K).choose K := by
      simpa [Nat.centralBinom] using succ_mul_catalan_eq_centralBinom K
    have h3 : (2 * K).choose K ≤ 4 ^ K := by
      have hsum := Nat.sum_range_choose (2 * K)
      have hle : (2 * K).choose K ≤ ∑ i ∈ Finset.range (2 * K + 1), (2 * K).choose i :=
        Finset.single_le_sum (fun i _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
      have hpow : 2 ^ (2 * K) = 4 ^ K := by rw [pow_mul]; norm_num
      omega
    have h4 : (K + 1) * treeSubtreeCount N K ≤ 4 ^ K := by nlinarith
    have h4r : ((K : ℝ) + 1) * (treeSubtreeCount N K : ℝ) ≤ (4 : ℝ) ^ K := by exact_mod_cast h4
    exact (le_div_iff₀' (by positivity : (0 : ℝ) < (K : ℝ) + 1)).mpr h4r
  have he_gt : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have he_lt : Real.exp 1 < (3 : ℝ) := by linarith [Real.exp_one_lt_d9]
  constructor
  · intro _
    have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
    have he2_lt : (Real.exp 1) ^ 2 < 256 := by nlinarith [Real.exp_pos 1]
    calc (treeSubtreeCount N K : ℝ) ≤ (4 : ℝ) ^ K / ((K : ℝ) + 1) := hcat
      _ ≤ (4 : ℝ) ^ K / (K : ℝ) := by
          exact div_le_div_of_nonneg_left (by positivity) hKpos (by linarith)
      _ ≤ (4 : ℝ) ^ (K + 4) / ((K : ℝ) * (Real.exp 1) ^ 2) := by
          rw [pow_add, div_le_div_iff₀ hKpos (mul_pos hKpos (pow_pos (Real.exp_pos 1) 2))]
          have hp4 : (0 : ℝ) ≤ (4 : ℝ) ^ K := by positivity
          have h256 : (Real.exp 1) ^ 2 ≤ (4 : ℝ) ^ 4 := by
            have h9 : (Real.exp 1) ^ 2 ≤ (3 : ℝ) ^ 2 :=
              pow_le_pow_left₀ (le_of_lt (Real.exp_pos 1)) (le_of_lt he_lt) 2
            linarith [show (3 : ℝ) ^ 2 ≤ (4 : ℝ) ^ 4 by norm_num]
          calc (4 : ℝ) ^ K * ((K : ℝ) * (Real.exp 1) ^ 2)
              = ((4 : ℝ) ^ K * (K : ℝ)) * (Real.exp 1) ^ 2 := by ring
            _ ≤ ((4 : ℝ) ^ K * (K : ℝ)) * (4 : ℝ) ^ 4 :=
                mul_le_mul_of_nonneg_left h256 (mul_nonneg hp4 (le_of_lt hKpos))
            _ = (4 : ℝ) ^ K * (4 : ℝ) ^ 4 * (K : ℝ) := by ring
  · intro _
    calc (treeSubtreeCount N K : ℝ) ≤ (4 : ℝ) ^ K / ((K : ℝ) + 1) := hcat
      _ ≤ (2 * Real.exp 1) ^ K / ((K : ℝ) + 1) := by
          exact div_le_div_of_nonneg_right
            (pow_le_pow_left₀ (by norm_num) (by linarith) K) (by positivity)

-- =========================================================================
-- Block energy bound (Needell-Tropp Proposition 3.5, blockwise)
-- =========================================================================

lemma block_energy_bound {J N M K : ℕ} (hK1 : 1 ≤ K) (hKN : K ≤ N)
    (Φ : Matrix (Fin M) (Fin J × Fin N) ℝ) {δ : ℝ}
    (hrip : HasSetRIP {X | inSubspaceModel (blockSubspaceModel J N K hKN) X} Φ δ)
    (V : Fin J × Fin N → ℝ) :
    l2Norm (Matrix.mulVec Φ V) ≤
      Real.sqrt (1 + δ) * (mixedNorm22 V + (1 / Real.sqrt (K : ℝ)) * mixedNorm21 V) := by
  -- Sort Fin N by decreasing colNorm V
  let σ : Equiv.Perm (Fin N) := Tuple.sort (fun n : Fin N => -(colNorm V n))
  have hanti : ∀ (i j : Fin N), i ≤ j → colNorm V (σ j) ≤ colNorm V (σ i) := by
    intro i j hij
    have h := Tuple.monotone_sort (fun n : Fin N => -(colNorm V n)) hij
    change -(colNorm V (σ i)) ≤ -(colNorm V (σ j)) at h
    linarith
  let numChunks : ℕ := (N + K - 1) / K
  let chunk (t : ℕ) : Finset (Fin N) :=
    Finset.univ.filter (fun n : Fin N => t * K ≤ (σ.symm n).1 ∧ (σ.symm n).1 < (t + 1) * K)
  let Vchunk (t : ℕ) : Fin J × Fin N → ℝ :=
    fun p => if p.2 ∈ chunk t then V p else 0
  have hchunk_card : ∀ t : ℕ, (chunk t).card ≤ K := by
    intro t
    have hsub : (chunk t).image (fun n => (σ.symm n).1) ⊆ Finset.Ico (t * K) ((t + 1) * K) := by
      intro x hx
      obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hx
      have := (Finset.mem_filter.mp hn).2
      exact Finset.mem_Ico.mpr this
    have hinj : Set.InjOn (fun n : Fin N => (σ.symm n).1) (chunk t) := by
      intro a _ b _ hab
      exact σ.symm.injective (Fin.ext hab)
    calc (chunk t).card = ((chunk t).image (fun n => (σ.symm n).1)).card :=
          (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.Ico (t * K) ((t + 1) * K)).card := Finset.card_le_card hsub
      _ = K := by rw [Nat.card_Ico, add_mul, one_mul]; omega
  have hchunk_full : ∀ t : ℕ, (t + 1) * K ≤ N → (chunk t).card = K := by
    intro t ht
    have heq : (chunk t).image (fun n => (σ.symm n).1) = Finset.Ico (t * K) ((t + 1) * K) := by
      ext x
      simp only [Finset.mem_image, chunk, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_Ico]
      constructor
      · rintro ⟨n, hn, rfl⟩; exact hn
      · intro hx
        refine ⟨σ ⟨x, by omega⟩, ?_, ?_⟩
        · simpa using hx
        · simp
    have hinj : Set.InjOn (fun n : Fin N => (σ.symm n).1) (chunk t) := by
      intro a _ b _ hab
      exact σ.symm.injective (Fin.ext hab)
    calc (chunk t).card = ((chunk t).image (fun n => (σ.symm n).1)).card :=
          (Finset.card_image_of_injOn hinj).symm
      _ = (Finset.Ico (t * K) ((t + 1) * K)).card := by rw [heq]
      _ = K := by rw [Nat.card_Ico, add_mul, one_mul]; omega
  have hV_sum : V = ∑ t ∈ Finset.range numChunks, Vchunk t := by
    funext p
    rw [Finset.sum_apply]
    set idx := (σ.symm p.2).1
    set t0 := idx / K
    have ht0_mem : t0 ∈ Finset.range numChunks := by
      rw [Finset.mem_range]
      have hidx : idx < N := (σ.symm p.2).2
      have hlt : idx < numChunks * K := by
        have h1 : N ≤ numChunks * K := by
          have hdm := Nat.div_add_mod (N + K - 1) K
          have hlt := Nat.mod_lt (N + K - 1) (by omega : 0 < K)
          change K * numChunks + (N + K - 1) % K = N + K - 1 at hdm
          rw [mul_comm] at hdm
          omega
        omega
      exact (Nat.div_lt_iff_lt_mul (by omega : 0 < K)).mpr hlt
    have hp_in : p.2 ∈ chunk t0 := by
      simp only [chunk, Finset.mem_filter, Finset.mem_univ, true_and, t0, idx]
      constructor
      · exact Nat.div_mul_le_self _ _
      · have := Nat.div_add_mod idx K
        have := Nat.mod_lt idx (by omega : 0 < K)
        nlinarith
    rw [Finset.sum_eq_single t0]
    · simp [Vchunk, hp_in]
    · intro t _ ht
      have hnot : p.2 ∉ chunk t := by
        intro hmem
        have ⟨h1, h2⟩ := (Finset.mem_filter.mp hmem).2
        have : idx / K = t := by
          apply Nat.div_eq_of_lt_le h1 (by simpa [add_mul, one_mul] using h2)
        exact ht this.symm
      simp [Vchunk, hnot]
    · intro h; exact absurd ht0_mem h
  have hVchunk_mem : ∀ t : ℕ, inSubspaceModel (blockSubspaceModel J N K hKN) (Vchunk t) := by
    intro t
    have hcard := hchunk_card t
    obtain ⟨Ω, hsub, hΩcard⟩ :=
      Finset.exists_superset_card_eq hcard (by simpa using hKN)
    refine ⟨(Finset.univ : Finset (Fin J)).product Ω, ?_, ?_⟩
    · simp only [blockSubspaceModel, Finset.mem_image, Finset.mem_powersetCard,
        Finset.subset_univ, true_and]
      exact ⟨Ω, hΩcard, rfl⟩
    · intro p hp
      have hnot : p.2 ∉ chunk t := fun h =>
        hp (Finset.mem_product.mpr ⟨Finset.mem_univ p.1, hsub h⟩)
      simp [Vchunk, hnot]
  have hVchunk_22 : ∀ t : ℕ,
      l2Norm (Vchunk t) = Real.sqrt (∑ n ∈ chunk t, (colNorm V n) ^ 2) := by
    intro t
    rw [l2Norm, l2NormSq, Fintype.sum_prod_type_right]
    congr 1
    have h1 : (∑ n : Fin N, ∑ j : Fin J, (Vchunk t (j, n)) ^ 2) =
        ∑ n ∈ chunk t, ∑ j : Fin J, (V (j, n)) ^ 2 := by
      rw [← Finset.sum_subset (Finset.subset_univ (chunk t))]
      · refine Finset.sum_congr rfl ?_
        intro n hn
        refine Finset.sum_congr rfl ?_
        intro j _
        simp [Vchunk, hn]
      · intro n _ hn
        simp [Vchunk, hn]
    rw [h1]
    refine Finset.sum_congr rfl ?_
    intro n _
    rw [colNorm, Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _))]
  have hcol_le : ∀ t : ℕ, (t + 1) * K ≤ N →
      ∀ n2 ∈ chunk (t + 1), colNorm V n2 ≤ (1 / (K : ℝ)) * ∑ n1 ∈ chunk t, colNorm V n1 := by
    intro t ht n2 hn2
    have hn2_ge : (t + 1) * K ≤ (σ.symm n2).1 := (Finset.mem_filter.mp hn2).2.1
    have hle_each : ∀ n1 ∈ chunk t, colNorm V n2 ≤ colNorm V n1 := by
      intro n1 hn1
      have hn1_lt : (σ.symm n1).1 < (t + 1) * K := (Finset.mem_filter.mp hn1).2.2
      have hord : σ.symm n1 ≤ σ.symm n2 := Fin.le_iff_val_le_val.mpr (by omega)
      simpa using hanti (σ.symm n1) (σ.symm n2) hord
    have hsum : (K : ℝ) * colNorm V n2 ≤ ∑ n1 ∈ chunk t, colNorm V n1 := by
      have := Finset.sum_le_sum hle_each
      rw [Finset.sum_const, hchunk_full t ht, nsmul_eq_mul] at this
      exact this
    have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [one_div_mul_eq_div]
    exact (le_div_iff₀' hKpos).mpr hsum
  have hstep_norm : ∀ t : ℕ,
      l2Norm (Vchunk (t + 1)) ≤ (1 / Real.sqrt (K : ℝ)) * ∑ n ∈ chunk t, colNorm V n := by
    intro t
    by_cases hfull : (t + 1) * K ≤ N
    · have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
      set m := (1 / (K : ℝ)) * ∑ n ∈ chunk t, colNorm V n
      have hm_nn : 0 ≤ m := mul_nonneg (by positivity) (Finset.sum_nonneg (fun _ _ => Real.sqrt_nonneg _))
      have hsq : ∑ n ∈ chunk (t + 1), (colNorm V n) ^ 2 ≤ (K : ℝ) * m ^ 2 := by
        calc ∑ n ∈ chunk (t + 1), (colNorm V n) ^ 2
            ≤ ∑ _ ∈ chunk (t + 1), m ^ 2 := by
              refine Finset.sum_le_sum ?_
              intro n hn
              exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (hcol_le t hfull n hn) 2
          _ = ((chunk (t + 1)).card : ℝ) * m ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (K : ℝ) * m ^ 2 := mul_le_mul_of_nonneg_right (by exact_mod_cast hchunk_card (t + 1)) (sq_nonneg m)
      have heq : (K : ℝ) * m ^ 2 = ((1 / Real.sqrt (K : ℝ)) * ∑ n ∈ chunk t, colNorm V n) ^ 2 := by
        simp only [m, mul_pow, one_div, inv_pow, Real.sq_sqrt (le_of_lt hKpos)]
        field_simp [ne_of_gt hKpos]
      rw [hVchunk_22 (t + 1)]
      refine le_trans (Real.sqrt_le_sqrt hsq) ?_
      rw [heq]
      exact le_of_eq (Real.sqrt_sq (mul_nonneg (by positivity)
        (Finset.sum_nonneg (fun _ _ => Real.sqrt_nonneg _))))
    · have hempty : chunk (t + 1) = ∅ := by
        ext n
        simp only [chunk, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        intro ⟨h1, _⟩
        have := (σ.symm n).2
        omega
      rw [hVchunk_22 (t + 1), hempty]
      simp only [Finset.sum_empty, Real.sqrt_zero]
      exact mul_nonneg (by positivity) (Finset.sum_nonneg (fun _ _ => Real.sqrt_nonneg _))
  have hsum_chunks : ∑ t ∈ Finset.range numChunks, l2Norm (Vchunk t) ≤
      mixedNorm22 V + (1 / Real.sqrt (K : ℝ)) * mixedNorm21 V := by
    have hnum_pos : 1 ≤ numChunks :=
      Nat.div_pos (by omega : K ≤ N + K - 1) (by omega : 0 < K)
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : numChunks ≠ 0)
    rw [hm, Finset.sum_range_succ']
    have h0 : l2Norm (Vchunk 0) ≤ mixedNorm22 V := by
      rw [hVchunk_22 0, mixedNorm22]
      exact Real.sqrt_le_sqrt (Finset.sum_le_univ_sum_of_nonneg (fun n => sq_nonneg (colNorm V n)))
    have htail : ∑ t ∈ Finset.range m, l2Norm (Vchunk (t + 1)) ≤
        (1 / Real.sqrt (K : ℝ)) * ∑ t ∈ Finset.range m, ∑ n ∈ chunk t, colNorm V n := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum (fun t _ => hstep_norm t)
    have hpart_le : ∑ t ∈ Finset.range m, ∑ n ∈ chunk t, colNorm V n ≤ mixedNorm21 V := by
      have hdisj : Set.PairwiseDisjoint (Finset.range m : Set ℕ) chunk := by
        intro t1 _ t2 _ hne
        simp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro n hn1 hn2
        have ⟨a1, b1⟩ := (Finset.mem_filter.mp hn1).2
        have ⟨a2, b2⟩ := (Finset.mem_filter.mp hn2).2
        have e1 : (σ.symm n).1 / K = t1 := Nat.div_eq_of_lt_le a1 (by simpa [add_mul, one_mul] using b1)
        have e2 : (σ.symm n).1 / K = t2 := Nat.div_eq_of_lt_le a2 (by simpa [add_mul, one_mul] using b2)
        exact hne (e1.symm.trans e2)
      rw [← Finset.sum_biUnion hdisj, mixedNorm21]
      exact Finset.sum_le_univ_sum_of_nonneg (fun n => Real.sqrt_nonneg _)
    have hfac_nn : 0 ≤ 1 / Real.sqrt (K : ℝ) := by positivity
    linarith [mul_le_mul_of_nonneg_left hpart_le hfac_nn]
  have hM_mul : Matrix.mulVec Φ V = ∑ t ∈ Finset.range numChunks, Matrix.mulVec Φ (Vchunk t) := by
    conv_lhs => rw [hV_sum]
    rw [← Matrix.mulVecLin_apply, map_sum]
    rfl
  calc l2Norm (Matrix.mulVec Φ V)
      = l2Norm (∑ t ∈ Finset.range numChunks, Matrix.mulVec Φ (Vchunk t)) := by rw [hM_mul]
    _ ≤ ∑ t ∈ Finset.range numChunks, l2Norm (Matrix.mulVec Φ (Vchunk t)) := l2Norm_sum_le _ _
    _ ≤ ∑ t ∈ Finset.range numChunks, Real.sqrt (1 + δ) * l2Norm (Vchunk t) := by
        refine Finset.sum_le_sum ?_
        intro t _
        rw [l2Norm, l2Norm, ← Real.sqrt_mul (by linarith [hrip.1])]
        exact Real.sqrt_le_sqrt (hrip.2 (Vchunk t) (hVchunk_mem t)).2
    _ = Real.sqrt (1 + δ) * ∑ t ∈ Finset.range numChunks, l2Norm (Vchunk t) := by
        rw [← Finset.mul_sum]
    _ ≤ Real.sqrt (1 + δ) * (mixedNorm22 V + (1 / Real.sqrt (K : ℝ)) * mixedNorm21 V) :=
        mul_le_mul_of_nonneg_left hsum_chunks (Real.sqrt_nonneg _)

-- =========================================================================
-- Formalized Claims 1 - 12 (with complete proofs)
-- =========================================================================

/-- Theorem 3: RAmP bound on the measurement energy of the structured approximation residual. -/
def claim_1 : Prop :=
  ∀ s : ℝ, 0 < s → ∃ C_s : ℝ, 0 < C_s ∧
    ∀ (N Mdim K : ℕ), 1 ≤ K → K ≤ N →
      ∀ (M : StructuredModel (Fin N)) (approx : (Fin N → ℝ) → ℕ → (Fin N → ℝ))
        (Φ : Matrix (Fin Mdim) (Fin N) ℝ) (ε : ℝ) (x : Fin N → ℝ),
        IsModelApprox M approx →
        HasNAP approx →
        IsStructuredCompressible M approx s x →
        HasRAmP approx Φ K ε (s - 1) →
        l2Norm (Matrix.mulVec Φ (x - approx x K)) ≤
          C_s * Real.sqrt (1 + ε) * (K : ℝ) ^ (-s) *
            Real.log (((N + K - 1) / K : ℕ) : ℝ) * modelSeminorm M approx s x

theorem prove_claim_1 : claim_1 := by
  intro s hs
  refine ⟨(2 : ℝ) ^ s + 1, by positivity, ?_⟩
  intro N Mdim K hK1 hKN M approx Φ ε x happrox _ hcomp hramp
  set m : ℕ := (N + K - 1) / K
  have hm1 : 1 ≤ m :=
    Nat.div_pos (by omega : K ≤ N + K - 1) (by omega : 0 < K)
  have hmK : N ≤ m * K := by
    have hdm := Nat.div_add_mod (N + K - 1) K
    have hlt := Nat.mod_lt (N + K - 1) (by omega : 0 < K)
    change K * m + (N + K - 1) % K = N + K - 1 at hdm
    rw [mul_comm] at hdm
    omega
  have hxm : approx x (m * K) = x := by
    have hx_mem : x ∈ modelSet M (m * K) := by
      by_cases hgt : N < m * K
      · refine ⟨Finset.univ, ?_, fun i hi => absurd (Finset.mem_univ i) hi⟩
        simp only [toSubspaceModel]
        rw [M.supports_gt (m * K) (by simpa using hgt)]
        simp
      · have heq : m * K = N := le_antisymm (le_of_not_gt hgt) hmK
        obtain ⟨Ω, hΩ⟩ := M.supports_nonempty (m * K)
        have hc : Ω.card = Fintype.card (Fin N) := by
          simpa [heq] using M.card_eq (m * K) (by simp [heq]) Ω hΩ
        refine ⟨Ω, hΩ, fun i hi => ?_⟩
        rw [Finset.eq_univ_of_card Ω hc] at hi
        exact absurd (Finset.mem_univ i) hi
    have hle := (happrox (m * K) x).2 x hx_mem
    rw [sub_self, l2Norm_zero] at hle
    have hz : l2Norm (x - approx x (m * K)) = 0 := le_antisymm hle (l2Norm_nonneg _)
    exact (sub_eq_zero.mp ((l2Norm_eq_zero_iff _).mp hz)).symm
  have htele : x - approx x K =
      ∑ j ∈ Finset.Icc 2 m, (approx x (j * K) - approx x ((j - 1) * K)) := by
    have hgen : ∀ k : ℕ, 1 ≤ k →
        approx x (k * K) - approx x K =
        ∑ j ∈ Finset.Icc 2 k, (approx x (j * K) - approx x ((j - 1) * K)) := by
      intro k hk
      induction k with
      | zero => omega
      | succ q ih =>
          by_cases hq : q = 0
          · subst hq; simp
          · have hIcc : Finset.Icc 2 (q + 1) = insert (q + 1) (Finset.Icc 2 q) := by
              ext a; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
            rw [hIcc, Finset.sum_insert (by simp), ← ih (by omega)]
            simp only [Nat.add_sub_cancel]
            abel
    conv_lhs => arg 1; rw [← hxm]
    exact hgen m hm1
  obtain ⟨hGnn, hGbound⟩ := modelSeminorm_bound M approx hcomp
  set G := modelSeminorm M approx s x
  have herr_any : ∀ t : ℕ, 1 ≤ t →
      l2Norm (x - approx x (t * K)) ≤ G * (K : ℝ) ^ (-s) * (t : ℝ) ^ (-s) := by
    intro t ht
    by_cases hle : t * K ≤ N
    · have h1 := hGbound (t * K) (by nlinarith) (by simpa using hle)
      have hpow : ((t * K : ℕ) : ℝ) ^ (-s) = (K : ℝ) ^ (-s) * (t : ℝ) ^ (-s) := by
        rw [Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg t) (Nat.cast_nonneg K), mul_comm]
      rw [modelError, hpow] at h1
      linarith
    · have hgt : Fintype.card (Fin N) < t * K := by simpa using lt_of_not_ge hle
      have hx_mem : x ∈ modelSet M (t * K) := by
        refine ⟨Finset.univ, ?_, fun i hi => absurd (Finset.mem_univ i) hi⟩
        simp only [toSubspaceModel]
        rw [M.supports_gt (t * K) hgt]; simp
      have hz := (happrox (t * K) x).2 x hx_mem
      rw [sub_self, l2Norm_zero] at hz
      have h0 : l2Norm (x - approx x (t * K)) = 0 := le_antisymm hz (l2Norm_nonneg _)
      rw [h0]
      exact mul_nonneg (mul_nonneg hGnn (Real.rpow_nonneg (Nat.cast_nonneg K) _))
        (Real.rpow_nonneg (Nat.cast_nonneg t) _)
  have hsum_step : ∀ j ∈ Finset.Icc 2 m,
      l2Norm (Matrix.mulVec Φ (approx x (j * K) - approx x ((j - 1) * K))) ≤
      ((2 : ℝ) ^ s + 1) * Real.sqrt (1 + ε) * (K : ℝ) ^ (-s) * G * ((1 : ℝ) / (j : ℝ)) := by
    intro j hj
    have hj2 : 2 ≤ j := (Finset.mem_Icc.mp hj).1
    have hjm : j ≤ m := (Finset.mem_Icc.mp hj).2
    have hres : approx x (j * K) - approx x ((j - 1) * K) ∈ residualSet approx j K := ⟨x, rfl⟩
    have hr := hramp.2 j (by omega) (by simpa [m] using hjm) _ hres
    have hjpos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (by omega)
    have hjm1pos : (0 : ℝ) < ((j - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hamp : l2Norm (Matrix.mulVec Φ (approx x (j * K) - approx x ((j - 1) * K))) ≤
        Real.sqrt (1 + ε) * (j : ℝ) ^ (s - 1) *
          l2Norm (approx x (j * K) - approx x ((j - 1) * K)) := by
      have hsq : (j : ℝ) ^ (2 * (s - 1)) = ((j : ℝ) ^ (s - 1)) ^ 2 := by
        rw [← Real.rpow_natCast ((j : ℝ) ^ (s - 1)) 2, ← Real.rpow_mul (le_of_lt hjpos)]
        congr 1; push_cast; ring
      rw [hsq] at hr
      have hrt := Real.sqrt_le_sqrt hr
      rw [Real.sqrt_mul (mul_nonneg (by linarith [hramp.1]) (sq_nonneg _)),
        Real.sqrt_mul (by linarith [hramp.1]),
        Real.sqrt_sq (Real.rpow_nonneg (le_of_lt hjpos) _)] at hrt
      exact hrt
    have hpiece : l2Norm (approx x (j * K) - approx x ((j - 1) * K)) ≤
        G * (K : ℝ) ^ (-s) * (((j - 1 : ℕ) : ℝ) ^ (-s) + (j : ℝ) ^ (-s)) := by
      have htri : l2Norm (approx x (j * K) - approx x ((j - 1) * K)) ≤
          l2Norm (x - approx x ((j - 1) * K)) + l2Norm (x - approx x (j * K)) := by
        have heq : approx x (j * K) - approx x ((j - 1) * K) =
            (x - approx x ((j - 1) * K)) - (x - approx x (j * K)) := by abel
        rw [heq]; exact l2Norm_sub_le _ _
      linarith [herr_any (j - 1) (by omega), herr_any j (by omega)]
    have halg : (j : ℝ) ^ (s - 1) * (((j - 1 : ℕ) : ℝ) ^ (-s) + (j : ℝ) ^ (-s)) ≤
        ((2 : ℝ) ^ s + 1) * ((1 : ℝ) / (j : ℝ)) := by
      have h1 : (j : ℝ) ^ (s - 1) * (j : ℝ) ^ (-s) = 1 / (j : ℝ) := by
        rw [← Real.rpow_add hjpos, show s - 1 + -s = -1 by ring, Real.rpow_neg_one, one_div]
      have h2 : (j : ℝ) ^ (s - 1) * ((j - 1 : ℕ) : ℝ) ^ (-s) ≤ (2 : ℝ) ^ s * (1 / (j : ℝ)) := by
        have hsplit : (j : ℝ) ^ (s - 1) = (j : ℝ) ^ s * (1 / (j : ℝ)) := by
          rw [show s - 1 = s + (-1) by ring, Real.rpow_add hjpos, Real.rpow_neg_one, one_div]
        rw [hsplit, show (j : ℝ) ^ s * (1 / (j : ℝ)) * ((j - 1 : ℕ) : ℝ) ^ (-s) =
            ((j : ℝ) / ((j - 1 : ℕ) : ℝ)) ^ s * (1 / (j : ℝ)) by
          rw [Real.div_rpow (le_of_lt hjpos) (le_of_lt hjm1pos), Real.rpow_neg (le_of_lt hjm1pos)]
          ring]
        have hratio : (j : ℝ) / ((j - 1 : ℕ) : ℝ) ≤ 2 := by
          rw [div_le_iff₀ hjm1pos]
          have : (j : ℝ) = ((j - 1 : ℕ) : ℝ) + 1 := by exact_mod_cast (by omega : j = (j - 1) + 1)
          have : (1 : ℝ) ≤ ((j - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ j - 1)
          linarith
        exact mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow (div_nonneg (le_of_lt hjpos) (le_of_lt hjm1pos)) hratio (le_of_lt hs))
          (by positivity)
      linarith
    have hfac_nn : 0 ≤ Real.sqrt (1 + ε) * (j : ℝ) ^ (s - 1) :=
      mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg (le_of_lt hjpos) _)
    calc l2Norm (Matrix.mulVec Φ (approx x (j * K) - approx x ((j - 1) * K)))
        ≤ Real.sqrt (1 + ε) * (j : ℝ) ^ (s - 1) *
            (G * (K : ℝ) ^ (-s) * (((j - 1 : ℕ) : ℝ) ^ (-s) + (j : ℝ) ^ (-s))) :=
          le_trans hamp (mul_le_mul_of_nonneg_left hpiece hfac_nn)
      _ = Real.sqrt (1 + ε) * G * (K : ℝ) ^ (-s) *
            ((j : ℝ) ^ (s - 1) * (((j - 1 : ℕ) : ℝ) ^ (-s) + (j : ℝ) ^ (-s))) := by ring
      _ ≤ Real.sqrt (1 + ε) * G * (K : ℝ) ^ (-s) *
            (((2 : ℝ) ^ s + 1) * ((1 : ℝ) / (j : ℝ))) :=
          mul_le_mul_of_nonneg_left halg
            (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hGnn)
              (Real.rpow_nonneg (Nat.cast_nonneg K) _))
      _ = ((2 : ℝ) ^ s + 1) * Real.sqrt (1 + ε) * (K : ℝ) ^ (-s) * G * ((1 : ℝ) / (j : ℝ)) := by
          ring
  have hM_sum : Matrix.mulVec Φ (x - approx x K) =
      ∑ j ∈ Finset.Icc 2 m, Matrix.mulVec Φ (approx x (j * K) - approx x ((j - 1) * K)) := by
    rw [htele, ← Matrix.mulVecLin_apply, map_sum]
    rfl
  calc l2Norm (Matrix.mulVec Φ (x - approx x K))
      = l2Norm (∑ j ∈ Finset.Icc 2 m, Matrix.mulVec Φ (approx x (j * K) - approx x ((j - 1) * K))) := by
          rw [hM_sum]
    _ ≤ ∑ j ∈ Finset.Icc 2 m, l2Norm (Matrix.mulVec Φ (approx x (j * K) - approx x ((j - 1) * K))) :=
          l2Norm_sum_le _ _
    _ ≤ ∑ j ∈ Finset.Icc 2 m,
          ((2 : ℝ) ^ s + 1) * Real.sqrt (1 + ε) * (K : ℝ) ^ (-s) * G * ((1 : ℝ) / (j : ℝ)) :=
          Finset.sum_le_sum hsum_step
    _ = ((2 : ℝ) ^ s + 1) * Real.sqrt (1 + ε) * (K : ℝ) ^ (-s) * G *
          ∑ j ∈ Finset.Icc 2 m, (1 : ℝ) / (j : ℝ) := by rw [← Finset.mul_sum]
    _ ≤ ((2 : ℝ) ^ s + 1) * Real.sqrt (1 + ε) * (K : ℝ) ^ (-s) * G * Real.log (m : ℝ) :=
          mul_le_mul_of_nonneg_left (harmonic_tail_le_log m hm1)
            (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (Real.sqrt_nonneg _))
              (Real.rpow_nonneg (Nat.cast_nonneg K) _)) hGnn)
    _ = ((2 : ℝ) ^ s + 1) * Real.sqrt (1 + ε) * (K : ℝ) ^ (-s) * Real.log (m : ℝ) * G := by ring

/-- Theorem 4 (Main): Recovery guarantee for model-based CoSaMP on K-structured sparse signals. -/
def claim_2 : Prop :=
  ∀ (N Mdim K : ℕ) (M : StructuredModel (Fin N))
    (approx1 approx2 : (Fin N → ℝ) → (Fin N → ℝ))
    (Φ : Matrix (Fin Mdim) (Fin N) ℝ) (x : Fin N → ℝ) (n : Fin Mdim → ℝ)
    (xhat : ℕ → (Fin N → ℝ)) (δ : ℝ),
    δ ≤ (0.1 : ℝ) →
    HasSetRIP (orderSum M K 4) Φ δ →
    x ∈ modelSet M K →
    IsBestApproxSet (modelSet M K) approx1 →
    IsBestApproxSet (orderSum M K 2) approx2 →
    IsSubspaceCoSaMP (toSubspaceModel M K) approx1 approx2 Φ (Matrix.mulVec Φ x + n) xhat →
    ∀ i : ℕ, l2Norm (x - xhat i) ≤ (2 : ℝ) ^ (-(i : ℤ)) * l2Norm x + 15 * l2Norm n

theorem prove_claim_2 : claim_2 := by
  intro N Mdim K M approx1 approx2 Φ x n xhat δ hδ1 hrip4 hx happrox1 happrox2 halg i
  exact subspace_cosamp_recovery (toSubspaceModel M K) approx1 approx2 Φ x n xhat
    hrip4.1 hδ1 hrip4 hx happrox1 happrox2 halg i

/-- Theorem 5 (Main): Recovery guarantee for model-based CoSaMP on s-structured compressible signals. -/
def claim_3 : Prop :=
  ∀ s : ℝ, 0 < s → ∃ C_s : ℝ, 0 < C_s ∧
    (∀ (N Mdim K : ℕ), 1 ≤ K → K ≤ N →
      ∀ (M : StructuredModel (Fin N)) (approx : (Fin N → ℝ) → ℕ → (Fin N → ℝ))
        (Φ : Matrix (Fin Mdim) (Fin N) ℝ) (ε : ℝ) (x : Fin N → ℝ),
        IsModelApprox M approx →
        HasNAP approx →
        IsStructuredCompressible M approx s x →
        HasRAmP approx Φ K ε (s - 1) →
        l2Norm (Matrix.mulVec Φ (x - approx x K)) ≤
          C_s * Real.sqrt (1 + ε) * (K : ℝ) ^ (-s) *
            Real.log (((N + K - 1) / K : ℕ) : ℝ) * modelSeminorm M approx s x) ∧
    (∀ (N Mdim K : ℕ), 1 ≤ K → K ≤ N →
      ∀ (M : StructuredModel (Fin N)) (approx : (Fin N → ℝ) → ℕ → (Fin N → ℝ))
        (approx2 : (Fin N → ℝ) → (Fin N → ℝ))
        (Φ : Matrix (Fin Mdim) (Fin N) ℝ) (x : Fin N → ℝ) (n : Fin Mdim → ℝ)
        (xhat : ℕ → (Fin N → ℝ)) (δ ε : ℝ),
        δ ≤ (0.1 : ℝ) →
        ε ≤ (0.1 : ℝ) →
        HasSetRIP (orderSum M K 4) Φ δ →
        HasRAmP approx Φ K ε (s - 1) →
        IsModelApprox M approx →
        HasNAP approx →
        IsStructuredCompressible M approx s x →
        IsBestApproxSet (orderSum M K 2) approx2 →
        IsSubspaceCoSaMP (toSubspaceModel M K) (fun v => approx v K) approx2
          Φ (Matrix.mulVec Φ x + n) xhat →
        ∀ i : ℕ, l2Norm (x - xhat i) ≤
          (2 : ℝ) ^ (-(i : ℤ)) * l2Norm x + 35 * l2Norm n +
          35 * C_s * modelSeminorm M approx s x * (K : ℝ) ^ (-s) *
            (1 + Real.log (((N + K - 1) / K : ℕ) : ℝ)))

theorem prove_claim_3 : claim_3 := by
  intro s hs
  obtain ⟨C_s, hCs_pos, hres⟩ := prove_claim_1 s hs
  -- We need C_s >= 1; actually from prove_claim_1 we directly pick C_s = 2^s + 1 > 1.
  -- To be self-contained without breaking opacity, re-derive with max C_s 1!
  let C' := max C_s 1
  have hC'1 : 1 ≤ C' := le_max_right _ _
  have hC'pos : 0 < C' := lt_of_lt_of_le (by norm_num) hC'1
  have hres' : ∀ (N Mdim K : ℕ), 1 ≤ K → K ≤ N →
      ∀ (M : StructuredModel (Fin N)) (approx : (Fin N → ℝ) → ℕ → (Fin N → ℝ))
        (Φ : Matrix (Fin Mdim) (Fin N) ℝ) (ε : ℝ) (x : Fin N → ℝ),
        IsModelApprox M approx → HasNAP approx → IsStructuredCompressible M approx s x →
        HasRAmP approx Φ K ε (s - 1) →
        l2Norm (Matrix.mulVec Φ (x - approx x K)) ≤
          C' * Real.sqrt (1 + ε) * (K : ℝ) ^ (-s) *
            Real.log (((N + K - 1) / K : ℕ) : ℝ) * modelSeminorm M approx s x := by
    intro N Mdim K hK1 hKN M approx Φ ε x ha hn hc hr
    have h := hres N Mdim K hK1 hKN M approx Φ ε x ha hn hc hr
    have hm1 : (1 : ℝ) ≤ (((N + K - 1) / K : ℕ) : ℝ) := by
      have hge1 : 1 ≤ (N + K - 1) / K := by
        have hdm := Nat.div_add_mod (N + K - 1) K
        have hlt := Nat.mod_lt (N + K - 1) (by omega : 0 < K)
        have hKpos : 0 < K := by omega
        exact Nat.div_pos (by omega) hKpos
      exact_mod_cast hge1
    have hlog_nn : 0 ≤ Real.log (((N + K - 1) / K : ℕ) : ℝ) := Real.log_nonneg hm1
    have hGnn := (modelSeminorm_bound M approx hc).1
    have hrest_nn : 0 ≤ Real.sqrt (1 + ε) * (K : ℝ) ^ (-s) *
        Real.log (((N + K - 1) / K : ℕ) : ℝ) * modelSeminorm M approx s x :=
      mul_nonneg (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _)
        (Real.rpow_nonneg (Nat.cast_nonneg K) _)) hlog_nn) hGnn
    have hmul : C_s * (Real.sqrt (1 + ε) * (K : ℝ) ^ (-s) *
        Real.log (((N + K - 1) / K : ℕ) : ℝ) * modelSeminorm M approx s x) ≤
        C' * (Real.sqrt (1 + ε) * (K : ℝ) ^ (-s) *
        Real.log (((N + K - 1) / K : ℕ) : ℝ) * modelSeminorm M approx s x) :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) hrest_nn
    linarith
  refine ⟨C', hC'pos, hres', ?_⟩
  intro N Mdim K hK1 hKN M approx approx2 Φ x n xhat δ ε hδ1 hε1 hrip4 hramp ha hn hc happrox2 halg i
  set xK := approx x K
  set ntilde := Matrix.mulVec Φ (x - xK) + n
  have hy_eq : Matrix.mulVec Φ x + n = Matrix.mulVec Φ xK + ntilde := by
    simp only [ntilde, Matrix.mulVec_sub]; abel
  rw [hy_eq] at halg
  have hxK_mem : xK ∈ modelSet M K := (ha K x).1
  have hrec := prove_claim_2 N Mdim K M (fun v => approx v K) approx2 Φ xK ntilde xhat δ
    hδ1 hrip4 hxK_mem (ha K) happrox2 halg i
  have htri : l2Norm (x - xhat i) ≤ l2Norm (xK - xhat i) + l2Norm (x - xK) := by
    have : x - xhat i = (xK - xhat i) + (x - xK) := by abel
    rw [this]; exact l2Norm_add_le _ _
  have hntilde : l2Norm ntilde ≤ l2Norm (Matrix.mulVec Φ (x - xK)) + l2Norm n :=
    l2Norm_add_le _ _
  have hxK_norm : l2Norm xK ≤ l2Norm x := by
    rw [show xK = approx x K from rfl, bestApprox_modelSet_eq_restrict ha K x]
    exact l2Norm_restrict_le x _
  have hphi_res := hres' N Mdim K hK1 hKN M approx Φ ε x ha hn hc hramp
  obtain ⟨hGnn, hGbound⟩ := modelSeminorm_bound M approx hc
  have hx_res : l2Norm (x - xK) ≤ modelSeminorm M approx s x * (K : ℝ) ^ (-s) := by
    simpa [modelError, xK] using hGbound K hK1 (by simpa using hKN)
  have hm1 : (1 : ℝ) ≤ (((N + K - 1) / K : ℕ) : ℝ) := by
    have hge1 : 1 ≤ (N + K - 1) / K :=
      Nat.div_pos (by omega) (by omega : 0 < K)
    exact_mod_cast hge1
  have hlog_nn : 0 ≤ Real.log (((N + K - 1) / K : ℕ) : ℝ) := Real.log_nonneg hm1
  have hsq11 : Real.sqrt (1 + ε) ≤ (1.05 : ℝ) := by
    rw [Real.sqrt_le_iff]; constructor <;> linarith
  have hpow_nn : (0 : ℝ) ≤ (2 : ℝ) ^ (-(i : ℤ)) := by positivity
  have hKs_nn : (0 : ℝ) ≤ (K : ℝ) ^ (-s) := Real.rpow_nonneg (Nat.cast_nonneg K) _
  have hGK_nn : (0 : ℝ) ≤ modelSeminorm M approx s x * (K : ℝ) ^ (-s) := mul_nonneg hGnn hKs_nn
  have hterm_log : 15 * (C' * Real.sqrt (1 + ε) * (K : ℝ) ^ (-s) *
      Real.log (((N + K - 1) / K : ℕ) : ℝ) * modelSeminorm M approx s x) ≤
      35 * C' * modelSeminorm M approx s x * (K : ℝ) ^ (-s) *
      Real.log (((N + K - 1) / K : ℕ) : ℝ) := by
    have hnn : 0 ≤ C' * modelSeminorm M approx s x * (K : ℝ) ^ (-s) *
        Real.log (((N + K - 1) / K : ℕ) : ℝ) := by
      rw [mul_assoc C']
      exact mul_nonneg (mul_nonneg (le_of_lt hC'pos) hGK_nn) hlog_nn
    nlinarith
  have hterm_1 : modelSeminorm M approx s x * (K : ℝ) ^ (-s) ≤
      35 * C' * modelSeminorm M approx s x * (K : ℝ) ^ (-s) := by
    nlinarith
  have hnn_n : 0 ≤ l2Norm n := l2Norm_nonneg n
  nlinarith

/-- Proposition 1: Upper bounds on the number of rooted connected subtrees of size K in a binary tree of size N. -/
def claim_4 : Prop :=
  ∀ (N K : ℕ), 1 ≤ N → 1 ≤ K →
    ((K : ℝ) ≥ Real.logb 2 (N : ℝ) →
      (treeSubtreeCount N K : ℝ) ≤ (4 : ℝ) ^ (K + 4) / ((K : ℝ) * (Real.exp 1) ^ 2)) ∧
    ((K : ℝ) < Real.logb 2 (N : ℝ) →
      (treeSubtreeCount N K : ℝ) ≤ (2 * Real.exp 1) ^ K / ((K : ℝ) + 1))

theorem prove_claim_4 : claim_4 := by
  intro N K _ hK
  exact treeSubtreeCount_bounds N K hK

/-- Proposition 2: Upper bound on the number of K-dimensional residual subspaces in the binary wavelet tree model. -/
def claim_5 : Prop :=
  ∀ (N K j : ℕ), 1 ≤ N → 1 ≤ K → 1 ≤ j →
    ((treeResidualSupports N K j).card : ℝ) ≤
      (2 * Real.exp 1) ^ (K * (2 * j + 1)) /
        (((K * j + K + 1 : ℕ) : ℝ) * ((K * j + 1 : ℕ) : ℝ))

theorem prove_claim_5 : claim_5 := by
  intro N K j _ _ _
  have hcard_le : (treeResidualSupports N K j).card ≤
      treeSubtreeCount N (min ((j - 1) * K) N) * treeSubtreeCount N (min (j * K) N) := by
    unfold treeResidualSupports treeSubtreeCount
    refine le_trans (Finset.card_image_le) ?_
    refine le_trans (Finset.card_filter_le _ _) ?_
    exact le_of_eq (Finset.card_product _ _)
  have hcat_bound : ∀ m : ℕ, (treeSubtreeCount N m : ℝ) ≤ (2 * Real.exp 1) ^ m / ((m : ℝ) + 1) := by
    intro m
    have h1 : treeSubtreeCount N m ≤ catalan m := treeSubtreeCount_le_catalan N m
    have h2 : (m + 1) * catalan m = (2 * m).choose m := by
      simpa [Nat.centralBinom] using succ_mul_catalan_eq_centralBinom m
    have h3 : (2 * m).choose m ≤ 4 ^ m := by
      have hsum := Nat.sum_range_choose (2 * m)
      have hle : (2 * m).choose m ≤ ∑ i ∈ Finset.range (2 * m + 1), (2 * m).choose i :=
        Finset.single_le_sum (fun i _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
      have hpow : 2 ^ (2 * m) = 4 ^ m := by rw [pow_mul]; norm_num
      omega
    have h4 : ((m : ℝ) + 1) * (treeSubtreeCount N m : ℝ) ≤ (4 : ℝ) ^ m := by
      exact_mod_cast (by nlinarith : (m + 1) * treeSubtreeCount N m ≤ 4 ^ m)
    have he_gt : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    calc (treeSubtreeCount N m : ℝ) ≤ (4 : ℝ) ^ m / ((m : ℝ) + 1) :=
          (le_div_iff₀' (by positivity : (0 : ℝ) < (m : ℝ) + 1)).mpr h4
      _ ≤ (2 * Real.exp 1) ^ m / ((m : ℝ) + 1) :=
          div_le_div_of_nonneg_right
            (pow_le_pow_left₀ (by norm_num) (by linarith) m) (by positivity)
  have hmono : ∀ a b : ℕ, a ≤ b →
      (2 * Real.exp 1) ^ a / ((a : ℝ) + 1) ≤ (2 * Real.exp 1) ^ b / ((b : ℝ) + 1) := by
    intro a b hab
    have he_gt : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    induction hab with
    | refl => exact le_refl _
    | @step m _ ih =>
        refine le_trans ih ?_
        rw [pow_succ, div_le_div_iff₀ (by positivity : (0 : ℝ) < (m : ℝ) + 1)
          (by positivity : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) + 1)]
        have hpow_nn : (0 : ℝ) ≤ (2 * Real.exp 1) ^ m := by positivity
        have hstep_c : ((m + 1 : ℕ) : ℝ) + 1 ≤ ((m : ℝ) + 1) * (2 * Real.exp 1) := by
          push_cast; nlinarith
        nlinarith
  have hm1_le : min ((j - 1) * K) N ≤ K * j := by
    calc min ((j - 1) * K) N ≤ (j - 1) * K := min_le_left _ _
      _ ≤ j * K := Nat.mul_le_mul_right K (by omega)
      _ = K * j := mul_comm _ _
  have hm2_le : min (j * K) N ≤ K * j + K := by
    calc min (j * K) N ≤ j * K := min_le_left _ _
      _ = K * j := mul_comm _ _
      _ ≤ K * j + K := Nat.le_add_right _ _
  have hb1 : (treeSubtreeCount N (min ((j - 1) * K) N) : ℝ) ≤
      (2 * Real.exp 1) ^ (K * j) / ((K * j + 1 : ℕ) : ℝ) := by
    refine le_trans (hcat_bound _) ?_
    simpa [Nat.cast_add, Nat.cast_one] using hmono _ _ hm1_le
  have hb2 : (treeSubtreeCount N (min (j * K) N) : ℝ) ≤
      (2 * Real.exp 1) ^ (K * j + K) / ((K * j + K + 1 : ℕ) : ℝ) := by
    refine le_trans (hcat_bound _) ?_
    simpa [Nat.cast_add, Nat.cast_one] using hmono _ _ hm2_le
  calc ((treeResidualSupports N K j).card : ℝ)
      ≤ (treeSubtreeCount N (min ((j - 1) * K) N) : ℝ) *
          (treeSubtreeCount N (min (j * K) N) : ℝ) := by exact_mod_cast hcard_le
    _ ≤ ((2 * Real.exp 1) ^ (K * j) / ((K * j + 1 : ℕ) : ℝ)) *
          ((2 * Real.exp 1) ^ (K * j + K) / ((K * j + K + 1 : ℕ) : ℝ)) :=
        mul_le_mul hb1 hb2 (Nat.cast_nonneg _) (by positivity)
    _ = (2 * Real.exp 1) ^ (K * (2 * j + 1)) /
          (((K * j + K + 1 : ℕ) : ℝ) * ((K * j + 1 : ℕ) : ℝ)) := by
        rw [div_mul_div_comm, ← pow_add, show K * j + (K * j + K) = K * (2 * j + 1) by ring]
        congr 1; ring

/-- Theorem 6 (Main): Recovery guarantee for block-based CoSaMP on block-sparse and block-compressible signals. -/
def claim_6 : Prop :=
  ∀ (J N Mdim K : ℕ) (_hJ : 1 ≤ J) (_hK1 : 1 ≤ K) (hKN : K ≤ N)
    (approx1 approx2 : (Fin J × Fin N → ℝ) → (Fin J × Fin N → ℝ))
    (Φ : Matrix (Fin Mdim) (Fin J × Fin N) ℝ)
    (X : Fin J × Fin N → ℝ) (n : Fin Mdim → ℝ)
    (Xhat : ℕ → (Fin J × Fin N → ℝ)) (δ : ℝ),
    let S := blockSubspaceModel J N K hKN
    δ ≤ (0.1 : ℝ) →
    HasSetRIP (subspaceOrderSum S 4) Φ δ →
    IsBestApproxSet {Z | inSubspaceModel S Z} approx1 →
    IsBestApproxSet (subspaceOrderSum S 2) approx2 →
    IsSubspaceCoSaMP S approx1 approx2 Φ (Matrix.mulVec Φ X + n) Xhat →
    ∀ i : ℕ, l2Norm (X - Xhat i) ≤
      (2 : ℝ) ^ (-(i : ℤ)) * l2Norm X +
      20 * (mixedNorm22 (X - approx1 X) + (1 / Real.sqrt (K : ℝ)) * mixedNorm21 (X - approx1 X) +
        l2Norm n)

theorem prove_claim_6 : claim_6 := by
  intro J N Mdim K _ hK1 hKN approx1 approx2 Φ X n Xhat δ S hδ1 hrip4 happrox1 happrox2 halg i
  set XK := approx1 X
  set V := X - XK
  set ntilde := Matrix.mulVec Φ V + n
  have hy_eq : Matrix.mulVec Φ X + n = Matrix.mulVec Φ XK + ntilde := by
    simp only [ntilde, V, Matrix.mulVec_sub]; abel
  rw [hy_eq] at halg
  have hXK_mem : inSubspaceModel S XK := (happrox1 X).1
  have hrec := subspace_cosamp_recovery S approx1 approx2 Φ XK ntilde Xhat
    hrip4.1 hδ1 hrip4 hXK_mem happrox1 happrox2 halg i
  have hrip1 : HasSetRIP {Z | inSubspaceModel S Z} Φ δ :=
    ⟨hrip4.1, fun Z hZ => hrip4.2 Z (subspaceOrderSum_mono (by omega : 1 ≤ 4)
      (subspaceOrderSum_of_single hZ))⟩
  have hV_energy := block_energy_bound hK1 hKN Φ hrip1 V
  have hV_22 : l2Norm V = mixedNorm22 V := by
    rw [l2Norm, l2NormSq, mixedNorm22, Fintype.sum_prod_type_right]
    congr 1
    refine Finset.sum_congr rfl ?_
    intro col _
    rw [colNorm, Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _))]
  have hXK_norm : l2Norm XK ≤ l2Norm X := by
    have hiff : ∀ Z : Fin J × Fin N → ℝ, inSubspaceModel S Z ↔ Z ∈ subspaceOrderSum S 1 := by
      intro Z
      constructor
      · exact subspaceOrderSum_of_single
      · rintro ⟨f, hf, rfl⟩; simpa using hf 0
    have hb : IsBestApproxSet (subspaceOrderSum S 1) approx1 := fun Z =>
      ⟨(hiff _).mp (happrox1 Z).1, fun W hW => (happrox1 Z).2 W ((hiff W).mpr hW)⟩
    exact bestApprox_norm_le hb X
  have htri : l2Norm (X - Xhat i) ≤ l2Norm (XK - Xhat i) + l2Norm V := by
    have : X - Xhat i = (XK - Xhat i) + V := by simp only [V]; abel
    rw [this]; exact l2Norm_add_le _ _
  have hntilde : l2Norm ntilde ≤ l2Norm (Matrix.mulVec Φ V) + l2Norm n := l2Norm_add_le _ _
  have hsq11 : Real.sqrt (1 + δ) ≤ (1.06 : ℝ) := by
    rw [Real.sqrt_le_iff]; constructor <;> linarith
  have hm22_nn : 0 ≤ mixedNorm22 V := Real.sqrt_nonneg _
  have hm21_nn : 0 ≤ (1 / Real.sqrt (K : ℝ)) * mixedNorm21 V :=
    mul_nonneg (by positivity) (Finset.sum_nonneg (fun _ _ => Real.sqrt_nonneg _))
  have hn_nn : 0 ≤ l2Norm n := l2Norm_nonneg n
  have hpow_nn : (0 : ℝ) ≤ (2 : ℝ) ^ (-(i : ℤ)) := by positivity
  nlinarith

/-- Lemma 1: Six operator-norm bounds derived from the model-based RIP for a subspace support. -/
def claim_7 : Prop :=
  ∀ (N Mdim K : ℕ) (M : StructuredModel (Fin N))
    (Φ : Matrix (Fin Mdim) (Fin N) ℝ) (Ω : Finset (Fin N)) (δ : ℝ),
    δ < 1 →
    HasSetRIP (modelSet M K) Φ δ →
    Ω ∈ M.supports K →
    (∀ u : Fin Mdim → ℝ,
      l2Norm (Matrix.mulVec (subCols Φ Ω).transpose u) ≤ Real.sqrt (1 + δ) * l2Norm u) ∧
    (∀ (P : Matrix Ω (Fin Mdim) ℝ), IsMoorePenrose (subCols Φ Ω) P →
      ∀ u : Fin Mdim → ℝ, l2Norm (Matrix.mulVec P u) ≤ (1 / Real.sqrt (1 - δ)) * l2Norm u) ∧
    (∀ u : Ω → ℝ, l2Norm (Matrix.mulVec (gramMat Φ Ω) u) ≤ (1 + δ) * l2Norm u) ∧
    (∀ u : Ω → ℝ, (1 - δ) * l2Norm u ≤ l2Norm (Matrix.mulVec (gramMat Φ Ω) u)) ∧
    (∀ u : Ω → ℝ, l2Norm (Matrix.mulVec (gramMat Φ Ω)⁻¹ u) ≤ (1 / (1 - δ)) * l2Norm u) ∧
    (∀ u : Ω → ℝ, (1 / (1 + δ)) * l2Norm u ≤ l2Norm (Matrix.mulVec (gramMat Φ Ω)⁻¹ u))

theorem prove_claim_7 : claim_7 := by
  intro N Mdim K M Φ Ω δ hδ1 hrip hΩ
  have hsub_rip : ∀ v : Ω → ℝ,
      (1 - δ) * l2NormSq v ≤ l2NormSq (Matrix.mulVec (subCols Φ Ω) v) ∧
      l2NormSq (Matrix.mulVec (subCols Φ Ω) v) ≤ (1 + δ) * l2NormSq v := by
    intro v
    have hv_mem : extSub Ω v ∈ modelSet M K :=
      ⟨Ω, hΩ, fun i hi => by simp [extSub, hi]⟩
    rw [mulVec_subCols_eq, ← extSub_normSq Ω v]
    exact hrip.2 (extSub Ω v) hv_mem
  have hb := subCols_rip_bounds Φ Ω hrip.1 hδ1 hsub_rip
  refine ⟨hb.1, ?_, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2.1, hb.2.2.2.2.2⟩
  intro P hP u
  have hPeq : P = pinvCols Φ Ω :=
    isMoorePenrose_unique hP (pinvCols_isMoorePenrose Φ Ω hδ1 (fun v => (hsub_rip v).1))
  rw [hPeq]
  exact hb.2.1 u

/-- Lemma 2: Cross-support correlation bound under second-order model-based RIP. -/
def claim_8 : Prop :=
  ∀ (N Mdim K : ℕ) (M : StructuredModel (Fin N))
    (Φ : Matrix (Fin Mdim) (Fin N) ℝ) (Ω : Finset (Fin N)) (x : Fin N → ℝ) (δ : ℝ),
    HasSetRIP (orderSum M K 2) Φ δ →
    Ω ∈ M.supports K →
    x ∈ modelSet M K →
    l2Norm (Matrix.mulVec (subCols Φ Ω).transpose (Matrix.mulVec Φ (restrictVec x Ωᶜ))) ≤
      δ * l2Norm (restrictVec x Ωᶜ)

theorem prove_claim_8 : claim_8 := by
  intro N Mdim K M Φ Ω x δ hrip2 hΩ hx
  refine cross_rip_bound Φ Ω (restrictVec x Ωᶜ) hrip2.1 ?_ ?_
  · intro i hi; simp [restrictVec, hi]
  · intro u hu
    have hu_mem : u ∈ orderSum M K 1 :=
      subspaceOrderSum_of_single (inSubspaceModel_of_supp_sub hΩ hu)
    have hv_mem : restrictVec x Ωᶜ ∈ orderSum M K 1 :=
      subspaceOrderSum_of_single (inSubspaceModel_restrict hx _)
    have hadd := hrip2.2 (u + restrictVec x Ωᶜ) (subspaceOrderSum_add hu_mem hv_mem)
    have hsub := hrip2.2 (u - restrictVec x Ωᶜ) (subspaceOrderSum_sub hu_mem hv_mem)
    exact ⟨hadd.1, hadd.2, hsub.1, hsub.2⟩

/-- Lemma 3 (Identification): Residual correlation pruning identifies most of the residual energy. -/
def claim_9 : Prop :=
  ∀ (N Mdim K : ℕ) (M : StructuredModel (Fin N))
    (approx2 : (Fin N → ℝ) → (Fin N → ℝ))
    (Φ : Matrix (Fin Mdim) (Fin N) ℝ) (s : Fin N → ℝ) (n : Fin Mdim → ℝ) (δ : ℝ),
    δ ≤ (0.1 : ℝ) →
    HasSetRIP (orderSum M K 4) Φ δ →
    s ∈ orderSum M K 2 →
    IsBestApproxSet (orderSum M K 2) approx2 →
    let e := Matrix.mulVec Φ.transpose (Matrix.mulVec Φ s + n)
    let Ω := vecSupp (approx2 e)
    (∃ T : Finset (Fin N), isSupportOfOrderSum M K 2 T ∧ Ω ⊆ T) ∧
    l2Norm (restrictVec s Ωᶜ) ≤ (0.2223 : ℝ) * l2Norm s + (2.34 : ℝ) * l2Norm n

theorem prove_claim_9 : claim_9 := by
  intro N Mdim K M approx2 Φ s n δ hδ1 hrip4 hs happrox2
  exact subspace_id_bound (toSubspaceModel M K) approx2 Φ s n hrip4.1 hδ1 hrip4 hs happrox2

/-- Lemma 4 (Support Merger): Union of identified support and previous iterate has size at most 3K and captures residual energy. -/
def claim_10 : Prop :=
  ∀ (N K : ℕ) (M : StructuredModel (Fin N))
    (Ω : Finset (Fin N)) (x xhat : Fin N → ℝ),
    K ≤ N →
    Ω.card ≤ 2 * K →
    xhat ∈ modelSet M K →
    let Λ := Ω ∪ vecSupp xhat
    Λ.card ≤ 3 * K ∧ l2Norm (restrictVec x Λᶜ) ≤ l2Norm (restrictVec (x - xhat) Ωᶜ)

theorem prove_claim_10 : claim_10 := by
  intro N K M Ω x xhat hKN hΩcard hxhat
  refine ⟨?_, subspace_merge_bound Ω x xhat⟩
  obtain ⟨T, hT, hsupp⟩ := hxhat
  have hsub : vecSupp xhat ⊆ T := by
    intro i hi
    have hne : xhat i ≠ 0 := (Finset.mem_filter.mp hi).2
    by_contra hnot
    exact hne (hsupp i hnot)
  have hTcard : T.card = K := M.card_eq K (by simpa using hKN) T hT
  have hxcard : (vecSupp xhat).card ≤ K := le_trans (Finset.card_le_card hsub) (le_of_eq hTcard)
  calc (Ω ∪ vecSupp xhat).card ≤ Ω.card + (vecSupp xhat).card := Finset.card_union_le _ _
    _ ≤ 2 * K + K := add_le_add hΩcard hxcard
    _ = 3 * K := by ring

/-- Lemma 5 (Estimation): Least-squares projection error on a 3K-subspace support. -/
def claim_11 : Prop :=
  ∀ (N Mdim K : ℕ) (M : StructuredModel (Fin N))
    (Φ : Matrix (Fin Mdim) (Fin N) ℝ) (x : Fin N → ℝ) (n : Fin Mdim → ℝ)
    (Λ : Finset (Fin N)) (b : Fin N → ℝ) (δ : ℝ),
    δ ≤ (0.1 : ℝ) →
    HasSetRIP (orderSum M K 4) Φ δ →
    x ∈ modelSet M K →
    isSupportOfOrderSum M K 3 Λ →
    (∀ j, j ∉ Λ → b j = 0) →
    (∃ P : Matrix Λ (Fin Mdim) ℝ, IsMoorePenrose (subCols Φ Λ) P ∧
      ∀ j (hj : j ∈ Λ), b j = Matrix.mulVec P (Matrix.mulVec Φ x + n) ⟨j, hj⟩) →
    l2Norm (x - b) ≤ (1.112 : ℝ) * l2Norm (restrictVec x Λᶜ) + (1.06 : ℝ) * l2Norm n

theorem prove_claim_11 : claim_11 := by
  intro N Mdim K M Φ x n Λ b δ hδ1 hrip4 hx hΛ hb0 hbP
  exact subspace_est_bound (toSubspaceModel M K) Φ x n Λ hrip4.1 hδ1 hrip4 hx hΛ b hb0 hbP

/-- Lemma 6 (Pruning): Best model-K approximation doubles the distance to the true signal at most. -/
def claim_12 : Prop :=
  ∀ (N K : ℕ) (M : StructuredModel (Fin N))
    (approx1 : (Fin N → ℝ) → (Fin N → ℝ)) (x b : Fin N → ℝ),
    x ∈ modelSet M K →
    IsBestApproxSet (modelSet M K) approx1 →
    l2Norm (x - approx1 b) ≤ 2 * l2Norm (x - b)

theorem prove_claim_12 : claim_12 := by
  intro N K M approx1 x b hx happrox1
  exact subspace_prune_bound (toSubspaceModel M K) approx1 x b hx happrox1

end Audit.A8142
