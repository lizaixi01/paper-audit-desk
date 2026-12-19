import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A8330

-- Basic Euclidean vector, support, restriction, and matrix helpers

noncomputable def l2Dot {ι : Type*} [Fintype ι] (x y : ι → ℝ) : ℝ :=
  ∑ i, x i * y i

noncomputable def l2NormSq {ι : Type*} [Fintype ι] (x : ι → ℝ) : ℝ :=
  ∑ i, (x i) ^ 2

noncomputable def l2Norm {ι : Type*} [Fintype ι] (x : ι → ℝ) : ℝ :=
  Real.sqrt (l2NormSq x)

noncomputable def l1Norm {ι : Type*} [Fintype ι] (x : ι → ℝ) : ℝ :=
  ∑ i, |x i|

noncomputable def vecSupp {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι → ℝ) : Finset ι :=
  Finset.univ.filter (fun i => x i ≠ 0)

def restrictVec {ι : Type*} [DecidableEq ι] (S : Finset ι) (x : ι → ℝ) : ι → ℝ :=
  fun i => if i ∈ S then x i else 0

def IsSparse {d : ℕ} (m : ℕ) (v : Fin d → ℝ) : Prop :=
  (vecSupp v).card ≤ m

-- Definition 1.1: Restricted Isometry Condition (RIC) with parameters (m, ε), ε ∈ (0, 1).
def IsRIC {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ) (m : ℕ) (ε : ℝ) : Prop :=
  0 < ε ∧ ε < 1 ∧
  ∀ v : Fin d → ℝ, IsSparse m v →
    (1 - ε) * l2Norm v ≤ l2Norm (Φ.mulVec v) ∧
    l2Norm (Φ.mulVec v) ≤ (1 + ε) * l2Norm v

-- Column subspace range(Φ_I) in ℝ^N.
def colRange {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ) (I : Finset (Fin d)) :
    Submodule ℝ (Fin N → ℝ) where
  carrier := { y | ∃ z : Fin d → ℝ, vecSupp z ⊆ I ∧ Φ.mulVec z = y }
  add_mem' := by
    rintro _ _ ⟨z₁, hz₁, rfl⟩ ⟨z₂, hz₂, rfl⟩
    refine ⟨z₁ + z₂, ?_, by rw [Matrix.mulVec_add]⟩
    intro i hi
    simp only [vecSupp, Finset.mem_filter, Finset.mem_univ, true_and, Pi.add_apply] at hi
    by_cases h1 : z₁ i = 0
    · apply hz₂
      simp only [vecSupp, Finset.mem_filter, Finset.mem_univ, true_and]
      intro h2
      exact hi (by simp [h1, h2])
    · apply hz₁
      simp only [vecSupp, Finset.mem_filter, Finset.mem_univ, true_and]
      exact h1
  zero_mem' := by
    refine ⟨0, ?_, Matrix.mulVec_zero Φ⟩
    intro i hi
    simp [vecSupp] at hi
  smul_mem' := by
    rintro c _ ⟨z, hz, rfl⟩
    refine ⟨c • z, ?_, by rw [Matrix.mulVec_smul]⟩
    intro i hi
    simp only [vecSupp, Finset.mem_filter, Finset.mem_univ, true_and, Pi.smul_apply,
      smul_eq_mul] at hi
    apply hz
    simp only [vecSupp, Finset.mem_filter, Finset.mem_univ, true_and]
    exact right_ne_zero_of_mul hi

-- Orthogonal projection y = P_L x in ℝ^N onto a linear subspace L.
def IsOrthProj {N : ℕ} (L : Submodule ℝ (Fin N → ℝ)) (x y : Fin N → ℝ) : Prop :=
  y ∈ L ∧ ∀ z ∈ L, l2Dot (x - y) z = 0

-- ROMP algorithm predicates (relational to allow arbitrary tie-breaking).

def IsIdentifySet {d : ℕ} (n : ℕ) (u : Fin d → ℝ) (J : Finset (Fin d)) : Prop :=
  J ⊆ vecSupp u ∧
  J.card = min n (vecSupp u).card ∧
  ∀ i ∈ J, ∀ j ∈ vecSupp u, j ∉ J → |u j| ≤ |u i|

def IsComparable {d : ℕ} (u : Fin d → ℝ) (J₀ : Finset (Fin d)) : Prop :=
  ∀ i ∈ J₀, ∀ j ∈ J₀, |u i| ≤ 2 * |u j|

def IsRegularizeSet {d : ℕ} (u : Fin d → ℝ) (J J₀ : Finset (Fin d)) : Prop :=
  J₀ ⊆ J ∧
  IsComparable u J₀ ∧
  ∀ K : Finset (Fin d), K ⊆ J → IsComparable u K →
    l2Norm (restrictVec K u) ≤ l2Norm (restrictVec J₀ u)

def IsUpdateResidual {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ) (x : Fin N → ℝ)
    (I : Finset (Fin d)) (r : Fin N → ℝ) : Prop :=
  ∃ y : Fin d → ℝ,
    vecSupp y ⊆ I ∧
    (∀ z : Fin d → ℝ, vecSupp z ⊆ I →
      l2Norm (x - Φ.mulVec y) ≤ l2Norm (x - Φ.mulVec z)) ∧
    r = x - Φ.mulVec y

def ROMPStep {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ) (n : ℕ) (x : Fin N → ℝ)
    (I : Finset (Fin d)) (r : Fin N → ℝ)
    (J J₀ : Finset (Fin d)) (I' : Finset (Fin d)) (r' : Fin N → ℝ) : Prop :=
  r ≠ 0 ∧
  IsIdentifySet n (Φ.transpose.mulVec r) J ∧
  IsRegularizeSet (Φ.transpose.mulVec r) J J₀ ∧
  I' = I ∪ J₀ ∧
  IsUpdateResidual Φ x I' r'

def ValidROMPTrace {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ) (n : ℕ) (x : Fin N → ℝ)
    (t : ℕ) (I : ℕ → Finset (Fin d)) (r : ℕ → Fin N → ℝ) : Prop :=
  I 0 = ∅ ∧ r 0 = x ∧
  ∀ k < t, ∃ J J₀ : Finset (Fin d),
    ROMPStep Φ n x (I k) (r k) J J₀ (I (k + 1)) (r (k + 1))

-- Standing setup inside the proof of Theorem 3.1 (Section 3, lines 583-586 and 706-743).
def ROMPIterContext {N d : ℕ} (n : ℕ) (Φ : Matrix (Fin N) (Fin d) ℝ) (ε : ℝ)
    (v : Fin d → ℝ) (I : Finset (Fin d)) (r : Fin N → ℝ)
    (J J₀ : Finset (Fin d)) : Prop :=
  ε = (0.03 : ℝ) / Real.sqrt (Real.logb 2 (n : ℝ)) ∧
  IsRIC Φ (2 * n) ε ∧
  v ≠ 0 ∧
  IsSparse n v ∧
  (vecSupp v ∪ I).card ≤ 2 * n ∧
  IsUpdateResidual Φ (Φ.mulVec v) I r ∧
  r ≠ 0 ∧
  IsIdentifySet n (Φ.transpose.mulVec r) J ∧
  IsRegularizeSet (Φ.transpose.mulVec r) J J₀

-- Elementary inner product and norm lemmas

private lemma l2NormSq_nonneg {ι : Type*} [Fintype ι] (x : ι → ℝ) : 0 ≤ l2NormSq x :=
  Finset.sum_nonneg (fun _ _ => sq_nonneg _)

private lemma l2Norm_nonneg {ι : Type*} [Fintype ι] (x : ι → ℝ) : 0 ≤ l2Norm x :=
  Real.sqrt_nonneg _

private lemma l2Norm_sq {ι : Type*} [Fintype ι] (x : ι → ℝ) : (l2Norm x) ^ 2 = l2NormSq x :=
  Real.sq_sqrt (l2NormSq_nonneg x)

private lemma l2Dot_self {ι : Type*} [Fintype ι] (x : ι → ℝ) : l2Dot x x = l2NormSq x := by
  simp only [l2Dot, l2NormSq, sq]

private lemma l2Dot_comm {ι : Type*} [Fintype ι] (x y : ι → ℝ) : l2Dot x y = l2Dot y x := by
  simp only [l2Dot]
  refine Finset.sum_congr rfl (fun i _ => mul_comm (x i) (y i))

private lemma l2Dot_add_left {ι : Type*} [Fintype ι] (x y z : ι → ℝ) :
    l2Dot (x + y) z = l2Dot x z + l2Dot y z := by
  simp only [l2Dot, Pi.add_apply, add_mul, Finset.sum_add_distrib]

private lemma l2Dot_add_right {ι : Type*} [Fintype ι] (x y z : ι → ℝ) :
    l2Dot x (y + z) = l2Dot x y + l2Dot x z := by
  simp only [l2Dot, Pi.add_apply, mul_add, Finset.sum_add_distrib]

private lemma l2Dot_sub_left {ι : Type*} [Fintype ι] (x y z : ι → ℝ) :
    l2Dot (x - y) z = l2Dot x z - l2Dot y z := by
  simp only [l2Dot, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

private lemma l2Dot_sub_right {ι : Type*} [Fintype ι] (x y z : ι → ℝ) :
    l2Dot x (y - z) = l2Dot x y - l2Dot x z := by
  simp only [l2Dot, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

private lemma l2Dot_neg_right {ι : Type*} [Fintype ι] (x y : ι → ℝ) :
    l2Dot x (-y) = -l2Dot x y := by
  simp only [l2Dot, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]

private lemma l2Dot_smul_left {ι : Type*} [Fintype ι] (c : ℝ) (x y : ι → ℝ) :
    l2Dot (c • x) y = c * l2Dot x y := by
  simp only [l2Dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

private lemma l2Dot_smul_right {ι : Type*} [Fintype ι] (c : ℝ) (x y : ι → ℝ) :
    l2Dot x (c • y) = c * l2Dot x y := by
  rw [l2Dot_comm, l2Dot_smul_left, l2Dot_comm]

private lemma l2Dot_zero_right {ι : Type*} [Fintype ι] (x : ι → ℝ) : l2Dot x 0 = 0 := by
  simp [l2Dot]

private lemma l2Dot_zero_left {ι : Type*} [Fintype ι] (x : ι → ℝ) : l2Dot 0 x = 0 := by
  simp [l2Dot]

private lemma l2NormSq_add {ι : Type*} [Fintype ι] (x y : ι → ℝ) :
    l2NormSq (x + y) = l2NormSq x + 2 * l2Dot x y + l2NormSq y := by
  rw [← l2Dot_self, l2Dot_add_left, l2Dot_add_right, l2Dot_add_right, l2Dot_comm y x,
    l2Dot_self, l2Dot_self]
  ring

private lemma l2NormSq_sub {ι : Type*} [Fintype ι] (x y : ι → ℝ) :
    l2NormSq (x - y) = l2NormSq x - 2 * l2Dot x y + l2NormSq y := by
  rw [← l2Dot_self, l2Dot_sub_left, l2Dot_sub_right, l2Dot_sub_right, l2Dot_comm y x,
    l2Dot_self, l2Dot_self]
  ring

private lemma l2NormSq_smul {ι : Type*} [Fintype ι] (c : ℝ) (x : ι → ℝ) :
    l2NormSq (c • x) = c ^ 2 * l2NormSq x := by
  simp only [l2NormSq, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.mul_sum]

private lemma l2Norm_smul {ι : Type*} [Fintype ι] (c : ℝ) (x : ι → ℝ) :
    l2Norm (c • x) = |c| * l2Norm x := by
  unfold l2Norm
  rw [l2NormSq_smul, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

private lemma l2NormSq_neg {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    l2NormSq (-x) = l2NormSq x := by
  simp [l2NormSq]

private lemma l2NormSq_eq_zero_iff {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    l2NormSq x = 0 ↔ x = 0 := by
  constructor
  · intro h
    funext i
    have hi : (x i) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (x j))).mp h i (Finset.mem_univ i)
    exact sq_eq_zero_iff.mp hi
  · rintro rfl
    simp [l2NormSq]

private lemma l2Norm_eq_zero_iff {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    l2Norm x = 0 ↔ x = 0 := by
  unfold l2Norm
  rw [Real.sqrt_eq_zero (l2NormSq_nonneg x), l2NormSq_eq_zero_iff]

private lemma l2Norm_pos_of_ne_zero {ι : Type*} [Fintype ι] {x : ι → ℝ} (hx : x ≠ 0) :
    0 < l2Norm x :=
  lt_of_le_of_ne (l2Norm_nonneg x) (fun h => hx ((l2Norm_eq_zero_iff x).mp h.symm))

private lemma abs_l2Dot_le {ι : Type*} [Fintype ι] (x y : ι → ℝ) :
    |l2Dot x y| ≤ l2Norm x * l2Norm y := by
  have hsq : (l2Dot x y) ^ 2 ≤ l2NormSq x * l2NormSq y := by
    simpa [l2Dot, l2NormSq] using (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x y)
  have h1 : |l2Dot x y| = Real.sqrt ((l2Dot x y) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
  rw [h1]
  unfold l2Norm
  rw [← Real.sqrt_mul (l2NormSq_nonneg x)]
  exact Real.sqrt_le_sqrt hsq

private lemma l2Dot_le_norm_mul {ι : Type*} [Fintype ι] (x y : ι → ℝ) :
    l2Dot x y ≤ l2Norm x * l2Norm y :=
  le_trans (le_abs_self _) (abs_l2Dot_le x y)

private lemma l2Norm_add_le {ι : Type*} [Fintype ι] (x y : ι → ℝ) :
    l2Norm (x + y) ≤ l2Norm x + l2Norm y := by
  have h1 : (l2Norm (x + y)) ^ 2 ≤ (l2Norm x + l2Norm y) ^ 2 := by
    rw [l2Norm_sq, l2NormSq_add]
    have hcs := l2Dot_le_norm_mul x y
    nlinarith [l2Norm_sq x, l2Norm_sq y]
  nlinarith [l2Norm_nonneg (x + y), l2Norm_nonneg x, l2Norm_nonneg y]

private lemma l2Norm_sub_le {ι : Type*} [Fintype ι] (x y : ι → ℝ) :
    l2Norm (x - y) ≤ l2Norm x + l2Norm y := by
  have h : x - y = x + (-y) := sub_eq_add_neg x y
  rw [h]
  calc l2Norm (x + (-y)) ≤ l2Norm x + l2Norm (-y) := l2Norm_add_le x (-y)
    _ = l2Norm x + l2Norm y := by simp [l2Norm, l2NormSq_neg]

private lemma l2Norm_sub_ge {ι : Type*} [Fintype ι] (x y : ι → ℝ) :
    l2Norm x - l2Norm y ≤ l2Norm (x - y) := by
  have h : x = (x - y) + y := by abel
  have hle := l2Norm_add_le (x - y) y
  rw [← h] at hle
  linarith

private lemma l2Norm_sub_ge_rev {ι : Type*} [Fintype ι] (x y : ι → ℝ) :
    l2Norm y - l2Norm (x - y) ≤ l2Norm x := by
  have h : y = x - (x - y) := by abel
  have hle := l2Norm_sub_le x (x - y)
  rw [← h] at hle
  linarith

private lemma l2NormSq_eq_sum_supp {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι → ℝ) :
    l2NormSq x = ∑ i ∈ vecSupp x, (x i) ^ 2 := by
  unfold l2NormSq
  symm
  refine Finset.sum_subset (Finset.subset_univ _) ?_
  intro i _ hi
  simp only [vecSupp, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi
  simp [hi]

private lemma l2NormSq_restrict {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Finset ι) (x : ι → ℝ) :
    l2NormSq (restrictVec S x) = ∑ i ∈ S, (x i) ^ 2 := by
  unfold l2NormSq restrictVec
  have h : ∀ i : ι, (if i ∈ S then x i else 0) ^ 2 = if i ∈ S then (x i) ^ 2 else 0 := by
    intro i; split_ifs <;> simp
  simp_rw [h]
  simp [Finset.sum_ite]

private lemma l1Norm_restrict {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Finset ι) (x : ι → ℝ) :
    l1Norm (restrictVec S x) = ∑ i ∈ S, |x i| := by
  unfold l1Norm restrictVec
  have h : ∀ i : ι, |if i ∈ S then x i else 0| = if i ∈ S then |x i| else 0 := by
    intro i; split_ifs <;> simp
  simp_rw [h]
  simp [Finset.sum_ite]

private lemma l2Norm_restrict_mono {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S T : Finset ι} (hST : S ⊆ T) (x : ι → ℝ) :
    l2Norm (restrictVec S x) ≤ l2Norm (restrictVec T x) := by
  unfold l2Norm
  refine Real.sqrt_le_sqrt ?_
  rw [l2NormSq_restrict, l2NormSq_restrict]
  exact Finset.sum_le_sum_of_subset_of_nonneg hST (fun _ _ _ => sq_nonneg _)

private lemma l2Norm_restrict_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Finset ι) (x : ι → ℝ) :
    l2Norm (restrictVec S x) ≤ l2Norm x := by
  unfold l2Norm
  refine Real.sqrt_le_sqrt ?_
  rw [l2NormSq_restrict]
  exact Finset.sum_le_univ_sum_of_nonneg (fun _ => sq_nonneg _)

private lemma restrictVec_sub {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (x y : ι → ℝ) :
    restrictVec S (x - y) = restrictVec S x - restrictVec S y := by
  funext i
  simp only [restrictVec, Pi.sub_apply]
  split_ifs <;> ring

private lemma restrictVec_add {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (x y : ι → ℝ) :
    restrictVec S (x + y) = restrictVec S x + restrictVec S y := by
  funext i
  simp only [restrictVec, Pi.add_apply]
  split_ifs <;> ring

private lemma restrictVec_eq_self_of_supp_subset {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Finset ι} {x : ι → ℝ} (h : vecSupp x ⊆ S) :
    restrictVec S x = x := by
  funext i
  simp only [restrictVec]
  split_ifs with hi
  · rfl
  · by_contra hxi
    exact hi (h (Finset.mem_filter.mpr ⟨Finset.mem_univ i, Ne.symm hxi⟩))

private lemma vecSupp_restrict_subset {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Finset ι) (x : ι → ℝ) :
    vecSupp (restrictVec S x) ⊆ S := by
  intro i hi
  have hne : restrictVec S x i ≠ 0 := (Finset.mem_filter.mp hi).2
  by_contra hni
  exact hne (if_neg hni)

private lemma vecSupp_restrict_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Finset ι) (x : ι → ℝ) :
    vecSupp (restrictVec S x) = S ∩ vecSupp x := by
  ext i
  simp only [vecSupp, restrictVec, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_inter]
  by_cases hi : i ∈ S <;> simp [hi]

private lemma l2Dot_restrict_left {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Finset ι) (x y : ι → ℝ) :
    l2Dot (restrictVec S x) y = l2Dot x (restrictVec S y) := by
  simp only [l2Dot, restrictVec]
  refine Finset.sum_congr rfl ?_
  intro i _
  split_ifs <;> ring

private lemma l2Dot_restrict_self {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Finset ι) (x y : ι → ℝ) :
    l2Dot (restrictVec S x) (restrictVec S y) = l2Dot x (restrictVec S y) := by
  simp only [l2Dot, restrictVec]
  refine Finset.sum_congr rfl ?_
  intro i _
  split_ifs <;> ring

private lemma l2Dot_eq_zero_of_disjoint_supp {ι : Type*} [Fintype ι] [DecidableEq ι]
    {x y : ι → ℝ} (h : Disjoint (vecSupp x) (vecSupp y)) :
    l2Dot x y = 0 := by
  unfold l2Dot
  refine Finset.sum_eq_zero ?_
  intro i _
  by_cases hx : x i = 0
  · simp [hx]
  · have hy : y i = 0 := by
      by_contra hny
      have hix : i ∈ vecSupp x := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hx⟩
      have hiy : i ∈ vecSupp y := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hny⟩
      exact Finset.disjoint_left.mp h hix hiy
    simp [hy]

private lemma l2Dot_mulVec_transpose {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ)
    (z : Fin N → ℝ) (w : Fin d → ℝ) :
    l2Dot (Φ.transpose.mulVec z) w = l2Dot z (Φ.mulVec w) := by
  simp only [l2Dot, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by ring))

private lemma l1_le_sqrt_card_mul_l2 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Finset ι) (x : ι → ℝ) :
    ∑ i ∈ S, |x i| ≤ Real.sqrt (S.card : ℝ) * l2Norm (restrictVec S x) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℝ)) (fun i => |x i|)
  have h1 : (∑ i ∈ S, |x i|) ^ 2 ≤ (S.card : ℝ) * ∑ i ∈ S, (x i) ^ 2 := by
    simpa [sq_abs] using hcs
  have h2 : Real.sqrt ((∑ i ∈ S, |x i|) ^ 2) = ∑ i ∈ S, |x i| :=
    Real.sqrt_sq (Finset.sum_nonneg (fun _ _ => abs_nonneg _))
  rw [← h2]
  unfold l2Norm
  rw [l2NormSq_restrict, ← Real.sqrt_mul (Nat.cast_nonneg _)]
  exact Real.sqrt_le_sqrt h1

private lemma abs_coord_le_l2Norm {ι : Type*} [Fintype ι] (x : ι → ℝ) (i : ι) :
    |x i| ≤ l2Norm x := by
  rw [← Real.sqrt_sq_eq_abs]
  unfold l2Norm l2NormSq
  exact Real.sqrt_le_sqrt (Finset.single_le_sum (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i))

private lemma l2Norm_sub_restrict_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Finset ι} {x y : ι → ℝ} (hy : restrictVec S y = 0) :
    l2Norm (restrictVec S x) ≤ l2Norm (restrictVec S (x - y)) := by
  rw [restrictVec_sub, hy, sub_zero]

private lemma vecSupp_sub_subset {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x y : ι → ℝ) :
    vecSupp (x - y) ⊆ vecSupp x ∪ vecSupp y := by
  intro i hi
  simp only [vecSupp, Finset.mem_filter, Finset.mem_univ, true_and, Pi.sub_apply,
    Finset.mem_union] at hi ⊢
  by_contra h
  push_neg at h
  exact hi (by simp [h.1, h.2])

private lemma vecSupp_add_subset {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x y : ι → ℝ) :
    vecSupp (x + y) ⊆ vecSupp x ∪ vecSupp y := by
  intro i hi
  simp only [vecSupp, Finset.mem_filter, Finset.mem_univ, true_and, Pi.add_apply,
    Finset.mem_union] at hi ⊢
  by_contra h
  push_neg at h
  exact hi (by simp [h.1, h.2])

private lemma vecSupp_smul_subset {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ℝ) (x : ι → ℝ) :
    vecSupp (c • x) ⊆ vecSupp x := by
  intro i hi
  simp only [vecSupp, Finset.mem_filter, Finset.mem_univ, true_and, Pi.smul_apply,
    smul_eq_mul] at hi ⊢
  exact right_ne_zero_of_mul hi

private lemma vecSupp_neg_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → ℝ) :
    vecSupp (-x) = vecSupp x := by
  ext i
  simp [vecSupp]

-- Orthogonal projection existence, uniqueness, and basic properties

private lemma colRange_mono {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ)
    {I J : Finset (Fin d)} (hIJ : I ⊆ J) :
    colRange Φ I ≤ colRange Φ J := by
  rintro y ⟨z, hz, rfl⟩
  exact ⟨z, Finset.Subset.trans hz hIJ, rfl⟩

private lemma exists_orthProj {N : ℕ} (L : Submodule ℝ (Fin N → ℝ)) (x : Fin N → ℝ) :
    ∃ y : Fin N → ℝ, IsOrthProj L x y := by
  let e : (Fin N → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin N) := (WithLp.linearEquiv 2 ℝ (Fin N → ℝ)).symm
  let L' : Submodule ℝ (EuclideanSpace ℝ (Fin N)) := L.map e.toLinearMap
  have : CompleteSpace L' := FiniteDimensional.completeSpace ℝ L'
  let p' : EuclideanSpace ℝ (Fin N) := L'.starProjection (e x)
  refine ⟨e.symm p', ?_, ?_⟩
  · have hp : p' ∈ L' := Submodule.starProjection_apply_mem L' (e x)
    rcases hp with ⟨w, hw, hwe⟩
    have : e.symm p' = w := by rw [← hwe]; exact e.symm_apply_apply w
    rwa [this]
  · intro z hz
    have hz' : e z ∈ L' := ⟨z, hz, rfl⟩
    have horth : inner ℝ (e x - p') (e z) = 0 := by
      have hmem : e x - p' ∈ L'ᗮ := Submodule.sub_starProjection_mem_orthogonal (e x)
      have h0 : inner ℝ (e z) (e x - p') = 0 := (Submodule.mem_orthogonal L' (e x - p')).mp hmem (e z) hz'
      rw [real_inner_comm]
      exact h0
    have hinner : ∀ a b : Fin N → ℝ, inner ℝ (e a) (e b) = l2Dot a b := by
      intro a b
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp only [dotProduct, star_trivial, l2Dot]
      refine Finset.sum_congr rfl (fun i _ => mul_comm (b i) (a i))
    have hsub : e (x - e.symm p') = e x - p' := by
      rw [map_sub, e.apply_symm_apply]
    rw [← hinner, hsub]
    exact horth

private lemma orthProj_unique {N : ℕ} {L : Submodule ℝ (Fin N → ℝ)} {x y₁ y₂ : Fin N → ℝ}
    (h1 : IsOrthProj L x y₁) (h2 : IsOrthProj L x y₂) : y₁ = y₂ := by
  have hmem : y₁ - y₂ ∈ L := L.sub_mem h1.1 h2.1
  have horth1 := h1.2 (y₁ - y₂) hmem
  have horth2 := h2.2 (y₁ - y₂) hmem
  have hzero : l2Dot (y₁ - y₂) (y₁ - y₂) = 0 := by
    have : y₁ - y₂ = (x - y₂) - (x - y₁) := by abel
    rw [this, l2Dot_sub_left, ← this, horth2, horth1, sub_self]
  rw [l2Dot_self, l2NormSq_eq_zero_iff] at hzero
  exact sub_eq_zero.mp hzero

private lemma orthProj_of_mem {N : ℕ} {L : Submodule ℝ (Fin N → ℝ)} {x : Fin N → ℝ} (hx : x ∈ L) :
    IsOrthProj L x x :=
  ⟨hx, fun z _ => by simp [l2Dot_zero_left]⟩

private lemma orthProj_eq_zero_of_orth {N : ℕ} {L : Submodule ℝ (Fin N → ℝ)} {x : Fin N → ℝ}
    (hx : ∀ z ∈ L, l2Dot x z = 0) :
    IsOrthProj L x 0 :=
  ⟨L.zero_mem, fun z hz => by rw [sub_zero]; exact hx z hz⟩

private lemma orthProj_sub {N : ℕ} {L : Submodule ℝ (Fin N → ℝ)} {x₁ x₂ y₁ y₂ : Fin N → ℝ}
    (h1 : IsOrthProj L x₁ y₁) (h2 : IsOrthProj L x₂ y₂) :
    IsOrthProj L (x₁ - x₂) (y₁ - y₂) := by
  refine ⟨L.sub_mem h1.1 h2.1, fun z hz => ?_⟩
  have : (x₁ - x₂) - (y₁ - y₂) = (x₁ - y₁) - (x₂ - y₂) := by abel
  rw [this, l2Dot_sub_left, h1.2 z hz, h2.2 z hz, sub_self]

private lemma orthProj_norm_le {N : ℕ} {L : Submodule ℝ (Fin N → ℝ)} {x y : Fin N → ℝ}
    (h : IsOrthProj L x y) : l2Norm y ≤ l2Norm x := by
  have hpyth : l2NormSq x = l2NormSq (x - y) + l2NormSq y := by
    have hx : x = (x - y) + y := by abel
    conv_lhs => rw [hx]
    rw [l2NormSq_add, h.2 y h.1]
    ring
  unfold l2Norm
  exact Real.sqrt_le_sqrt (by linarith [l2NormSq_nonneg (x - y)])

private lemma isUpdateResidual_iff_orthProj {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ)
    (x : Fin N → ℝ) (I : Finset (Fin d)) (r : Fin N → ℝ) :
    IsUpdateResidual Φ x I r ↔ ∃ p : Fin N → ℝ, IsOrthProj (colRange Φ I) x p ∧ r = x - p := by
  constructor
  · rintro ⟨y, hy, hmin, rfl⟩
    refine ⟨Φ.mulVec y, ⟨⟨y, hy, rfl⟩, ?_⟩, rfl⟩
    rintro w ⟨z, hz, rfl⟩
    by_cases hw : Φ.mulVec z = 0
    · rw [hw, l2Dot_zero_right]
    · set a : ℝ := l2Dot (x - Φ.mulVec y) (Φ.mulVec z)
      set b : ℝ := l2NormSq (Φ.mulVec z)
      have hb : 0 < b := lt_of_le_of_ne (l2NormSq_nonneg _)
        (fun h => hw ((l2NormSq_eq_zero_iff _).mp h.symm))
      set t : ℝ := a / b
      have hsupp : vecSupp (y + t • z) ⊆ I := by
        intro i hi
        have := vecSupp_add_subset y (t • z) hi
        rcases Finset.mem_union.mp this with h1 | h2
        · exact hy h1
        · exact hz (vecSupp_smul_subset t z h2)
      have hle := hmin (y + t • z) hsupp
      have hsq : l2NormSq (x - Φ.mulVec y) ≤ l2NormSq (x - Φ.mulVec (y + t • z)) := by
        have hn1 := l2Norm_nonneg (x - Φ.mulVec y)
        have hn2 := l2Norm_nonneg (x - Φ.mulVec (y + t • z))
        have h1 := sq_le_sq' (by linarith) hle
        simpa [l2Norm_sq] using h1
      rw [Matrix.mulVec_add, Matrix.mulVec_smul] at hsq
      have hrew : x - (Φ.mulVec y + t • Φ.mulVec z) = (x - Φ.mulVec y) - t • Φ.mulVec z := by abel
      have hsq_rhs : l2NormSq (x - (Φ.mulVec y + t • Φ.mulVec z)) =
          l2NormSq (x - Φ.mulVec y) - 2 * (t * a) + t ^ 2 * b := by
        rw [hrew, l2NormSq_sub, l2Dot_smul_right, l2NormSq_smul]
      rw [hsq_rhs] at hsq
      have hab : a ^ 2 / b ≤ 0 := by
        have : -2 * (t * a) + t ^ 2 * b = -(a ^ 2 / b) := by
          simp only [t]; field_simp; ring
        linarith
      have hnonneg : 0 ≤ a ^ 2 / b := div_nonneg (sq_nonneg a) hb.le
      have : a ^ 2 / b = 0 := le_antisymm hab hnonneg
      have ha2 : a ^ 2 = 0 := (div_eq_zero_iff.mp this).resolve_right hb.ne'
      exact sq_eq_zero_iff.mp ha2
  · rintro ⟨p, ⟨⟨y, hy, rfl⟩, horth⟩, rfl⟩
    refine ⟨y, hy, ?_, rfl⟩
    intro z hz
    have hmem : Φ.mulVec y - Φ.mulVec z ∈ colRange Φ I :=
      (colRange Φ I).sub_mem ⟨y, hy, rfl⟩ ⟨z, hz, rfl⟩
    have hpyth : l2NormSq (x - Φ.mulVec z) =
        l2NormSq (x - Φ.mulVec y) + l2NormSq (Φ.mulVec y - Φ.mulVec z) := by
      have h : x - Φ.mulVec z = (x - Φ.mulVec y) + (Φ.mulVec y - Φ.mulVec z) := by abel
      rw [h, l2NormSq_add, horth _ hmem]
      ring
    unfold l2Norm
    exact Real.sqrt_le_sqrt (by linarith [l2NormSq_nonneg (Φ.mulVec y - Φ.mulVec z)])

private lemma exists_updateResidual {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ)
    (x : Fin N → ℝ) (I : Finset (Fin d)) :
    ∃ r : Fin N → ℝ, IsUpdateResidual Φ x I r := by
  rcases exists_orthProj (colRange Φ I) x with ⟨p, hp⟩
  exact ⟨x - p, (isUpdateResidual_iff_orthProj Φ x I (x - p)).mpr ⟨p, hp, rfl⟩⟩

-- Existence of Identify and Regularize sets

private lemma exists_top_subset {α : Type*} [DecidableEq α] (f : α → ℝ) (S : Finset α) :
    ∀ k : ℕ, k ≤ S.card →
      ∃ T : Finset α, T ⊆ S ∧ T.card = k ∧ ∀ i ∈ T, ∀ j ∈ S, j ∉ T → f j ≤ f i
  | 0, _ => ⟨∅, Finset.empty_subset S, rfl, by simp⟩
  | k + 1, hk => by
    rcases exists_top_subset f S k (Nat.le_of_succ_le hk) with ⟨T, hTS, hTcard, hTmax⟩
    have hrem : (S \ T).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hempty
      have hsub : S ⊆ T := Finset.sdiff_eq_empty_iff_subset.mp hempty
      have hcard := Finset.card_le_card hsub
      omega
    rcases Finset.exists_max_image (S \ T) f hrem with ⟨a, ha, hamax⟩
    have haS : a ∈ S := (Finset.mem_sdiff.mp ha).1
    have haT : a ∉ T := (Finset.mem_sdiff.mp ha).2
    refine ⟨insert a T, Finset.insert_subset haS hTS, ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem haT, hTcard]
    · intro i hi j hjS hjni
      have hjT : j ∉ T := fun h => hjni (Finset.mem_insert_of_mem h)
      have hjST : j ∈ S \ T := Finset.mem_sdiff.mpr ⟨hjS, hjT⟩
      rcases Finset.mem_insert.mp hi with rfl | hiT
      · exact hamax j hjST
      · exact hTmax i hiT j hjS hjT

private lemma exists_identifySet {d : ℕ} (n : ℕ) (u : Fin d → ℝ) :
    ∃ J : Finset (Fin d), IsIdentifySet n u J := by
  have hk : min n (vecSupp u).card ≤ (vecSupp u).card := Nat.min_le_right _ _
  rcases exists_top_subset (fun i => |u i|) (vecSupp u) (min n (vecSupp u).card) hk
    with ⟨J, hJsub, hJcard, hJmax⟩
  exact ⟨J, hJsub, hJcard, hJmax⟩

private lemma exists_regularizeSet {d : ℕ} (u : Fin d → ℝ) (J : Finset (Fin d)) :
    ∃ J₀ : Finset (Fin d), IsRegularizeSet u J J₀ := by
  classical
  let fam : Finset (Finset (Fin d)) := J.powerset.filter (fun K => IsComparable u K)
  have hne : fam.Nonempty := by
    refine ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), ?_⟩⟩
    intro i hi; simp at hi
  rcases Finset.exists_max_image fam (fun K => l2Norm (restrictVec K u)) hne with ⟨J₀, hJ₀, hmax⟩
  have hJ₀mem := Finset.mem_filter.mp hJ₀
  have hJ₀sub : J₀ ⊆ J := Finset.mem_powerset.mp hJ₀mem.1
  refine ⟨J₀, hJ₀sub, hJ₀mem.2, ?_⟩
  intro K hKJ hKcomp
  exact hmax K (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hKJ, hKcomp⟩)

-- Energy maximality of Identify set J: ‖u|_J‖₂ ≥ ‖u|_S‖₂ for any |S| ≤ n.
private lemma identify_sum_sq_ge {d n : ℕ} {u : Fin d → ℝ} {J S : Finset (Fin d)}
    (hJ : IsIdentifySet n u J) (hS : S.card ≤ n) :
    ∑ i ∈ S, (u i) ^ 2 ≤ ∑ i ∈ J, (u i) ^ 2 := by
  set S' : Finset (Fin d) := S ∩ vecSupp u
  have hSeq : ∑ i ∈ S, (u i) ^ 2 = ∑ i ∈ S', (u i) ^ 2 := by
    symm
    refine Finset.sum_subset Finset.inter_subset_left ?_
    intro i hi hni
    have hz : u i = 0 := by
      by_contra hnz
      exact hni (Finset.mem_inter.mpr ⟨hi, by simp [vecSupp, hnz]⟩)
    simp [hz]
  rw [hSeq]
  have hS'card : S'.card ≤ J.card := by
    rw [hJ.2.1]
    exact le_min (le_trans (Finset.card_le_card Finset.inter_subset_left) hS)
      (Finset.card_le_card Finset.inter_subset_right)
  have hdiff : (S' \ J).card ≤ (J \ S').card := by
    have h1 := Finset.card_sdiff_add_card_inter S' J
    have h2 := Finset.card_sdiff_add_card_inter J S'
    rw [Finset.inter_comm] at h2
    omega
  have hsplitS : ∑ i ∈ S', (u i) ^ 2 = ∑ i ∈ S' \ J, (u i) ^ 2 + ∑ i ∈ S' ∩ J, (u i) ^ 2 := by
    have h1 := (Finset.sum_sdiff (f := fun i => (u i) ^ 2)
      (Finset.inter_subset_left (s₁ := S') (s₂ := J))).symm
    rw [Finset.sdiff_inter_self_left] at h1
    exact h1
  have hsplitJ : ∑ i ∈ J, (u i) ^ 2 = ∑ i ∈ J \ S', (u i) ^ 2 + ∑ i ∈ S' ∩ J, (u i) ^ 2 := by
    have h1 := (Finset.sum_sdiff (f := fun i => (u i) ^ 2)
      (Finset.inter_subset_right (s₁ := S') (s₂ := J))).symm
    rw [Finset.sdiff_inter_self_right] at h1
    exact h1
  rw [hsplitS, hsplitJ]
  suffices h : ∑ i ∈ S' \ J, (u i) ^ 2 ≤ ∑ i ∈ J \ S', (u i) ^ 2 by linarith
  by_cases hne : (S' \ J).Nonempty
  · have hJne : (J \ S').Nonempty := Finset.card_pos.mp (lt_of_lt_of_le (Finset.card_pos.mpr hne) hdiff)
    rcases Finset.exists_max_image (S' \ J) (fun i => (u i) ^ 2) hne with ⟨a, ha, hamax⟩
    rcases Finset.exists_min_image (J \ S') (fun i => (u i) ^ 2) hJne with ⟨b, hb, hbmin⟩
    have ha_supp : a ∈ vecSupp u := (Finset.mem_inter.mp (Finset.mem_sdiff.mp ha).1).2
    have ha_nJ : a ∉ J := (Finset.mem_sdiff.mp ha).2
    have hb_J : b ∈ J := (Finset.mem_sdiff.mp hb).1
    have hab : (u a) ^ 2 ≤ (u b) ^ 2 := by
      have habs : |u a| ≤ |u b| := hJ.2.2 b hb_J a ha_supp ha_nJ
      have := sq_le_sq' (by linarith [abs_nonneg (u a), abs_nonneg (u b)]) habs
      simpa [sq_abs] using this
    calc ∑ i ∈ S' \ J, (u i) ^ 2
        ≤ ∑ _i ∈ S' \ J, (u a) ^ 2 := Finset.sum_le_sum hamax
      _ = ((S' \ J).card : ℝ) * (u a) ^ 2 := by simp
      _ ≤ ((J \ S').card : ℝ) * (u b) ^ 2 := by
          exact mul_le_mul (Nat.cast_le.mpr hdiff) hab (sq_nonneg _) (Nat.cast_nonneg _)
      _ = ∑ _i ∈ J \ S', (u b) ^ 2 := by simp
      _ ≤ ∑ i ∈ J \ S', (u i) ^ 2 := Finset.sum_le_sum hbmin
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
    exact Finset.sum_nonneg (fun _ _ => sq_nonneg _)

private lemma identify_norm_ge {d n : ℕ} {u : Fin d → ℝ} {J S : Finset (Fin d)}
    (hJ : IsIdentifySet n u J) (hS : S.card ≤ n) :
    l2Norm (restrictVec S u) ≤ l2Norm (restrictVec J u) := by
  unfold l2Norm
  rw [l2NormSq_restrict, l2NormSq_restrict]
  exact Real.sqrt_le_sqrt (identify_sum_sq_ge hJ hS)

-- Consequences of RIC: pairwise inner product bound and local approximations

private lemma ric_disjoint_dot_le {N d m : ℕ} {Φ : Matrix (Fin N) (Fin d) ℝ} {ε : ℝ}
    (hric : IsRIC Φ m ε) {a b : Fin d → ℝ}
    (hdisj : Disjoint (vecSupp a) (vecSupp b))
    (hcard : (vecSupp a ∪ vecSupp b).card ≤ m) :
    |l2Dot (Φ.mulVec a) (Φ.mulVec b)| ≤ 2 * ε * l2Norm a * l2Norm b := by
  rcases hric with ⟨hε0, hε1, hbound⟩
  by_cases ha : a = 0
  · simp [ha, l2Dot_zero_left, l2Norm, l2NormSq]
  by_cases hb : b = 0
  · simp [hb, l2Dot_zero_right, l2Norm, l2NormSq]
  have hna : 0 < l2Norm a := l2Norm_pos_of_ne_zero ha
  have hnb : 0 < l2Norm b := l2Norm_pos_of_ne_zero hb
  set u : Fin d → ℝ := (l2Norm a)⁻¹ • a
  set v : Fin d → ℝ := (l2Norm b)⁻¹ • b
  have hnu : l2NormSq u = 1 := by
    rw [l2NormSq_smul, ← l2Norm_sq a]; field_simp
  have hnv : l2NormSq v = 1 := by
    rw [l2NormSq_smul, ← l2Norm_sq b]; field_simp
  have hduv : l2Dot u v = 0 := by
    rw [l2Dot_smul_left, l2Dot_smul_right, l2Dot_eq_zero_of_disjoint_supp hdisj]
    ring
  have hsupp_add : IsSparse m (u + v) := by
    refine le_trans (Finset.card_le_card ?_) hcard
    intro i hi
    rcases Finset.mem_union.mp (vecSupp_add_subset u v hi) with h1 | h2
    · exact Finset.mem_union_left _ (vecSupp_smul_subset _ a h1)
    · exact Finset.mem_union_right _ (vecSupp_smul_subset _ b h2)
  have hsupp_sub : IsSparse m (u - v) := by
    refine le_trans (Finset.card_le_card ?_) hcard
    intro i hi
    rcases Finset.mem_union.mp (vecSupp_sub_subset u v hi) with h1 | h2
    · exact Finset.mem_union_left _ (vecSupp_smul_subset _ a h1)
    · exact Finset.mem_union_right _ (vecSupp_smul_subset _ b h2)
  have hnorm_add : l2NormSq (u + v) = 2 := by rw [l2NormSq_add, hnu, hnv, hduv]; ring
  have hnorm_sub : l2NormSq (u - v) = 2 := by rw [l2NormSq_sub, hnu, hnv, hduv]; ring
  have hup := (hbound (u + v) hsupp_add).2
  have hlo := (hbound (u - v) hsupp_sub).1
  have hup_sq : l2NormSq (Φ.mulVec (u + v)) ≤ (1 + ε) ^ 2 * 2 := by
    have h1 := sq_le_sq' (by linarith [l2Norm_nonneg (Φ.mulVec (u + v)), l2Norm_nonneg (u + v)]) hup
    rw [l2Norm_sq, mul_pow, l2Norm_sq, hnorm_add] at h1
    exact h1
  have hlo_sq : (1 - ε) ^ 2 * 2 ≤ l2NormSq (Φ.mulVec (u - v)) := by
    have h1 := sq_le_sq' (by nlinarith [l2Norm_nonneg (Φ.mulVec (u - v)), l2Norm_nonneg (u - v)]) hlo
    rw [l2Norm_sq, mul_pow, l2Norm_sq, hnorm_sub] at h1
    exact h1
  have hpol : l2NormSq (Φ.mulVec (u + v)) - l2NormSq (Φ.mulVec (u - v)) =
      4 * l2Dot (Φ.mulVec u) (Φ.mulVec v) := by
    rw [Matrix.mulVec_add, Matrix.mulVec_sub, l2NormSq_add, l2NormSq_sub]
    ring
  have hdot_le : l2Dot (Φ.mulVec u) (Φ.mulVec v) ≤ 2 * ε := by linarith
  have hdot_ge : -2 * ε ≤ l2Dot (Φ.mulVec u) (Φ.mulVec v) := by
    have hsupp_add' : IsSparse m (u + (-v)) := by
      rw [← sub_eq_add_neg]; exact hsupp_sub
    have hsupp_sub' : IsSparse m (u - (-v)) := by
      rw [sub_neg_eq_add]; exact hsupp_add
    have hup' := (hbound (u + (-v)) hsupp_add').2
    have hlo' := (hbound (u - (-v)) hsupp_sub').1
    have hna' : l2NormSq (u + (-v)) = 2 := by rw [← sub_eq_add_neg]; exact hnorm_sub
    have hns' : l2NormSq (u - (-v)) = 2 := by rw [sub_neg_eq_add]; exact hnorm_add
    have hu' : l2NormSq (Φ.mulVec (u + (-v))) ≤ (1 + ε) ^ 2 * 2 := by
      have h1 := sq_le_sq' (by linarith [l2Norm_nonneg (Φ.mulVec (u + (-v))), l2Norm_nonneg (u + (-v))]) hup'
      rw [l2Norm_sq, mul_pow, l2Norm_sq, hna'] at h1; exact h1
    have hl' : (1 - ε) ^ 2 * 2 ≤ l2NormSq (Φ.mulVec (u - (-v))) := by
      have h1 := sq_le_sq' (by nlinarith [l2Norm_nonneg (Φ.mulVec (u - (-v))), l2Norm_nonneg (u - (-v))]) hlo'
      rw [l2Norm_sq, mul_pow, l2Norm_sq, hns'] at h1; exact h1
    have hpol' : l2NormSq (Φ.mulVec (u + (-v))) - l2NormSq (Φ.mulVec (u - (-v))) =
        4 * l2Dot (Φ.mulVec u) (Φ.mulVec (-v)) := by
      rw [Matrix.mulVec_add, Matrix.mulVec_sub, l2NormSq_add, l2NormSq_sub]; ring
    rw [Matrix.mulVec_neg, l2Dot_neg_right] at hpol'
    linarith
  have habs_uv : |l2Dot (Φ.mulVec u) (Φ.mulVec v)| ≤ 2 * ε :=
    abs_le.mpr ⟨by linarith, hdot_le⟩
  have hscale : l2Dot (Φ.mulVec a) (Φ.mulVec b) =
      l2Norm a * l2Norm b * l2Dot (Φ.mulVec u) (Φ.mulVec v) := by
    simp only [u, v, Matrix.mulVec_smul, l2Dot_smul_left, l2Dot_smul_right]
    field_simp
  rw [hscale, abs_mul, abs_of_nonneg (mul_nonneg hna.le hnb.le)]
  have := mul_le_mul_of_nonneg_left habs_uv (mul_nonneg hna.le hnb.le)
  linarith

-- Sharp almost-orthogonality inequality holding for ALL ε ∈ (0, 1).
private lemma ric_disjoint_range_dot_le {N d n : ℕ} {Φ : Matrix (Fin N) (Fin d) ℝ} {ε : ℝ}
    (hric : IsRIC Φ (2 * n) ε) {I J : Finset (Fin d)}
    (hdisj : Disjoint I J) (hcard : (I ∪ J).card ≤ 2 * n)
    {x y : Fin N → ℝ} (hx : x ∈ colRange Φ I) (hy : y ∈ colRange Φ J) :
    |l2Dot x y| ≤ 2 * ε * l2Norm x * l2Norm y := by
  rcases hric with ⟨hε0, hε1, hbound⟩
  rcases hx with ⟨a, ha, rfl⟩
  rcases hy with ⟨b, hb, rfl⟩
  by_cases hxa : Φ.mulVec a = 0
  · simp [hxa, l2Dot_zero_left, l2Norm, l2NormSq]
  by_cases hyb : Φ.mulVec b = 0
  · simp [hyb, l2Dot_zero_right, l2Norm, l2NormSq]
  have hna : 0 < l2Norm (Φ.mulVec a) := l2Norm_pos_of_ne_zero hxa
  have hnb : 0 < l2Norm (Φ.mulVec b) := l2Norm_pos_of_ne_zero hyb
  set u : Fin d → ℝ := (l2Norm (Φ.mulVec a))⁻¹ • a
  set v : Fin d → ℝ := (l2Norm (Φ.mulVec b))⁻¹ • b
  have hΦu : l2NormSq (Φ.mulVec u) = 1 := by
    rw [Matrix.mulVec_smul, l2NormSq_smul, ← l2Norm_sq]; field_simp
  have hΦv : l2NormSq (Φ.mulVec v) = 1 := by
    rw [Matrix.mulVec_smul, l2NormSq_smul, ← l2Norm_sq]; field_simp
  have hdisj_uv : Disjoint (vecSupp u) (vecSupp v) :=
    hdisj.mono (Finset.Subset.trans (vecSupp_smul_subset _ a) ha)
      (Finset.Subset.trans (vecSupp_smul_subset _ b) hb)
  have hduv : l2Dot u v = 0 := l2Dot_eq_zero_of_disjoint_supp hdisj_uv
  have hsupp_add : IsSparse (2 * n) (u + v) := by
    refine le_trans (Finset.card_le_card ?_) hcard
    intro i hi
    rcases Finset.mem_union.mp (vecSupp_add_subset u v hi) with h1 | h2
    · exact Finset.mem_union_left _ (ha (vecSupp_smul_subset _ a h1))
    · exact Finset.mem_union_right _ (hb (vecSupp_smul_subset _ b h2))
  have hsupp_sub : IsSparse (2 * n) (u - v) := by
    refine le_trans (Finset.card_le_card ?_) hcard
    intro i hi
    rcases Finset.mem_union.mp (vecSupp_sub_subset u v hi) with h1 | h2
    · exact Finset.mem_union_left _ (ha (vecSupp_smul_subset _ a h1))
    · exact Finset.mem_union_right _ (hb (vecSupp_smul_subset _ b h2))
  set S : ℝ := l2NormSq u + l2NormSq v
  set c : ℝ := l2Dot (Φ.mulVec u) (Φ.mulVec v)
  have hSadd : l2NormSq (u + v) = S := by rw [l2NormSq_add, hduv]; simp [S]
  have hSsub : l2NormSq (u - v) = S := by rw [l2NormSq_sub, hduv]; simp [S]
  have h1 : 2 + 2 * c ≤ (1 + ε) ^ 2 * S := by
    have hup := (hbound (u + v) hsupp_add).2
    have hsq := sq_le_sq' (by linarith [l2Norm_nonneg (Φ.mulVec (u + v)), l2Norm_nonneg (u + v)]) hup
    rw [l2Norm_sq, mul_pow, l2Norm_sq, hSadd, Matrix.mulVec_add, l2NormSq_add, hΦu, hΦv] at hsq
    linarith
  have h2 : (1 - ε) ^ 2 * S ≤ 2 - 2 * c := by
    have hlo := (hbound (u - v) hsupp_sub).1
    have hsq := sq_le_sq' (by nlinarith [l2Norm_nonneg (Φ.mulVec (u - v)), l2Norm_nonneg (u - v)]) hlo
    rw [l2Norm_sq, mul_pow, l2Norm_sq, hSsub, Matrix.mulVec_sub, l2NormSq_sub, hΦu, hΦv] at hsq
    linarith
  have h3 : (1 - ε) ^ 2 * S ≤ 2 + 2 * c := by
    have hlo := (hbound (u + v) hsupp_add).1
    have hsq := sq_le_sq' (by nlinarith [l2Norm_nonneg (Φ.mulVec (u + v)), l2Norm_nonneg (u + v)]) hlo
    rw [l2Norm_sq, mul_pow, l2Norm_sq, hSadd, Matrix.mulVec_add, l2NormSq_add, hΦu, hΦv] at hsq
    linarith
  have h4 : 2 - 2 * c ≤ (1 + ε) ^ 2 * S := by
    have hup := (hbound (u - v) hsupp_sub).2
    have hsq := sq_le_sq' (by linarith [l2Norm_nonneg (Φ.mulVec (u - v)), l2Norm_nonneg (u - v)]) hup
    rw [l2Norm_sq, mul_pow, l2Norm_sq, hSsub, Matrix.mulVec_sub, l2NormSq_sub, hΦu, hΦv] at hsq
    linarith
  have hcm : (1 - ε) ^ 2 * (2 + 2 * c) ≤ (1 + ε) ^ 2 * (2 - 2 * c) := by
    nlinarith [sq_nonneg (1 - ε), sq_nonneg (1 + ε)]
  have hcp : (1 - ε) ^ 2 * (2 - 2 * c) ≤ (1 + ε) ^ 2 * (2 + 2 * c) := by
    nlinarith [sq_nonneg (1 - ε), sq_nonneg (1 + ε)]
  have hc_le : c ≤ 2 * ε := by nlinarith [sq_nonneg ε]
  have hc_ge : -2 * ε ≤ c := by nlinarith [sq_nonneg ε]
  have hscale : l2Dot (Φ.mulVec a) (Φ.mulVec b) =
      l2Norm (Φ.mulVec a) * l2Norm (Φ.mulVec b) * c := by
    simp only [c, u, v, Matrix.mulVec_smul, l2Dot_smul_left, l2Dot_smul_right]
    field_simp
  rw [hscale, abs_mul, abs_of_nonneg (mul_nonneg hna.le hnb.le)]
  have habs : |c| ≤ 2 * ε := abs_le.mpr ⟨by linarith, hc_le⟩
  have := mul_le_mul_of_nonneg_left habs (mul_nonneg hna.le hnb.le)
  linarith

-- Proposition 3.2 (2): Spectral norm bound for all ε ∈ (0, 1).
private lemma ric_spectral_norm {N d n : ℕ} {Φ : Matrix (Fin N) (Fin d) ℝ} {ε : ℝ}
    (hric : IsRIC Φ (2 * n) ε) (z : Fin N → ℝ) {I : Finset (Fin d)} (hI : I.card ≤ 2 * n) :
    l2Norm (restrictVec I (Φ.transpose.mulVec z)) ≤ (1 + ε) * l2Norm z := by
  set w : Fin d → ℝ := restrictVec I (Φ.transpose.mulVec z)
  have hw_sparse : IsSparse (2 * n) w :=
    le_trans (Finset.card_le_card (vecSupp_restrict_subset I _)) hI
  have hsq : (l2Norm w) ^ 2 ≤ (1 + ε) * l2Norm z * l2Norm w := by
    calc (l2Norm w) ^ 2 = l2Dot w w := by rw [l2Norm_sq, l2Dot_self]
      _ = l2Dot (Φ.transpose.mulVec z) w := by
          rw [l2Dot_restrict_left]
          have : restrictVec I w = w :=
            restrictVec_eq_self_of_supp_subset (vecSupp_restrict_subset I _)
          rw [this]
      _ = l2Dot z (Φ.mulVec w) := l2Dot_mulVec_transpose Φ z w
      _ ≤ l2Norm z * l2Norm (Φ.mulVec w) := l2Dot_le_norm_mul z (Φ.mulVec w)
      _ ≤ l2Norm z * ((1 + ε) * l2Norm w) :=
          mul_le_mul_of_nonneg_left (hric.2.2 w hw_sparse).2 (l2Norm_nonneg z)
      _ = (1 + ε) * l2Norm z * l2Norm w := by ring
  by_cases hw : l2Norm w = 0
  · rw [hw]; exact mul_nonneg (by linarith [hric.1]) (l2Norm_nonneg z)
  · have hpos : 0 < l2Norm w := lt_of_le_of_ne (l2Norm_nonneg w) (Ne.symm hw)
    nlinarith

-- Proposition 3.2 (3): Almost orthogonality of projections for all ε ∈ (0, 1).
private lemma ric_proj_op_bound {N d n : ℕ} {Φ : Matrix (Fin N) (Fin d) ℝ} {ε : ℝ}
    (hric : IsRIC Φ (2 * n) ε) {I J : Finset (Fin d)}
    (hdisj : Disjoint I J) (hcard : (I ∪ J).card ≤ 2 * n)
    {z pJ pI : Fin N → ℝ}
    (hpJ : IsOrthProj (colRange Φ J) z pJ)
    (hpI : IsOrthProj (colRange Φ I) pJ pI) :
    l2Norm pI ≤ (2.2 : ℝ) * ε * l2Norm z := by
  have hsq : (l2Norm pI) ^ 2 ≤ 2 * ε * l2Norm pI * l2Norm pJ := by
    calc (l2Norm pI) ^ 2 = l2Dot pI pI := by rw [l2Norm_sq, l2Dot_self]
      _ = l2Dot pJ pI := by
          have horth := hpI.2 pI hpI.1
          rw [l2Dot_sub_left] at horth
          linarith
      _ ≤ |l2Dot pI pJ| := by rw [l2Dot_comm]; exact le_abs_self _
      _ ≤ 2 * ε * l2Norm pI * l2Norm pJ :=
          ric_disjoint_range_dot_le hric hdisj hcard hpI.1 hpJ.1
  have hpI_le : l2Norm pI ≤ 2 * ε * l2Norm pJ := by
    by_cases h0 : l2Norm pI = 0
    · rw [h0]; exact mul_nonneg (by linarith [hric.1]) (l2Norm_nonneg pJ)
    · have hpos : 0 < l2Norm pI := lt_of_le_of_ne (l2Norm_nonneg pI) (Ne.symm h0)
      nlinarith
  have hpJ_le : l2Norm pJ ≤ l2Norm z := orthProj_norm_le hpJ
  nlinarith [hric.1, l2Norm_nonneg z]

-- Proposition 3.2 (1) under the additional hypothesis ε ≤ 0.03.
private lemma ric_local_approx_of_le {N d n : ℕ} {Φ : Matrix (Fin N) (Fin d) ℝ} {ε : ℝ}
    (hric : IsRIC Φ (2 * n) ε) (hε_le : ε ≤ (0.03 : ℝ))
    {v : Fin d → ℝ} (hv : IsSparse n v) {I : Finset (Fin d)} (hI : I.card ≤ n) :
    l2Norm (restrictVec I (Φ.transpose.mulVec (Φ.mulVec v)) - restrictVec I v) ≤
      (2.03 : ℝ) * ε * l2Norm v := by
  set Γ : Finset (Fin d) := I ∪ vecSupp v
  have hΓ : Γ.card ≤ 2 * n := by
    calc Γ.card ≤ I.card + (vecSupp v).card := Finset.card_union_le I (vecSupp v)
      _ ≤ n + n := Nat.add_le_add hI hv
      _ = 2 * n := by omega
  set w : Fin d → ℝ := restrictVec I (Φ.transpose.mulVec (Φ.mulVec v)) - restrictVec I v
  have hw_supp : vecSupp w ⊆ I := by
    intro i hi
    rcases Finset.mem_union.mp (vecSupp_sub_subset _ _ hi) with h1 | h2
    · exact vecSupp_restrict_subset I _ h1
    · exact vecSupp_restrict_subset I _ h2
  have hw_Γ : vecSupp w ⊆ Γ := Finset.Subset.trans hw_supp Finset.subset_union_left
  have hv_Γ : vecSupp v ⊆ Γ := Finset.subset_union_right
  have hw_sparse : IsSparse (2 * n) w := le_trans (Finset.card_le_card hw_Γ) hΓ
  have hkey : ∀ a : Fin d → ℝ, IsSparse (2 * n) a →
      |l2Dot (Φ.mulVec a) (Φ.mulVec a) - l2Dot a a| ≤ (2.03 : ℝ) * ε * l2NormSq a := by
    intro a ha
    rcases hric.2.2 a ha with ⟨hlo, hhi⟩
    have hup_sq : l2NormSq (Φ.mulVec a) ≤ (1 + ε) ^ 2 * l2NormSq a := by
      have := sq_le_sq' (by linarith [l2Norm_nonneg (Φ.mulVec a), l2Norm_nonneg a]) hhi
      rw [l2Norm_sq, mul_pow, l2Norm_sq] at this; exact this
    have hlo_sq : (1 - ε) ^ 2 * l2NormSq a ≤ l2NormSq (Φ.mulVec a) := by
      have := sq_le_sq' (by nlinarith [l2Norm_nonneg (Φ.mulVec a), l2Norm_nonneg a, hric.2.1]) hlo
      rw [l2Norm_sq, mul_pow, l2Norm_sq] at this; exact this
    rw [l2Dot_self, l2Dot_self]
    refine abs_le.mpr ⟨?_, ?_⟩
    · nlinarith [l2NormSq_nonneg a, hric.1, sq_nonneg ε]
    · nlinarith [l2NormSq_nonneg a, hric.1]
  have hbilin : ∀ a b : Fin d → ℝ, vecSupp a ⊆ Γ → vecSupp b ⊆ Γ →
      |l2Dot (Φ.mulVec a) (Φ.mulVec b) - l2Dot a b| ≤ (2.03 : ℝ) * ε * l2Norm a * l2Norm b := by
    intro a b ha hb
    by_cases ha0 : a = 0
    · simp [ha0, l2Dot_zero_left, l2Norm, l2NormSq]
    by_cases hb0 : b = 0
    · simp [hb0, l2Dot_zero_right, l2Norm, l2NormSq]
    have hna : 0 < l2Norm a := l2Norm_pos_of_ne_zero ha0
    have hnb : 0 < l2Norm b := l2Norm_pos_of_ne_zero hb0
    set a' : Fin d → ℝ := (l2Norm a)⁻¹ • a
    set b' : Fin d → ℝ := (l2Norm b)⁻¹ • b
    have hna' : l2NormSq a' = 1 := by
      rw [l2NormSq_smul, ← l2Norm_sq a]; field_simp
    have hnb' : l2NormSq b' = 1 := by
      rw [l2NormSq_smul, ← l2Norm_sq b]; field_simp
    have hsp_add : IsSparse (2 * n) (a' + b') := by
      refine le_trans (Finset.card_le_card ?_) hΓ
      intro i hi
      rcases Finset.mem_union.mp (vecSupp_add_subset a' b' hi) with h1 | h2
      · exact ha (vecSupp_smul_subset _ a h1)
      · exact hb (vecSupp_smul_subset _ b h2)
    have hsp_sub : IsSparse (2 * n) (a' - b') := by
      refine le_trans (Finset.card_le_card ?_) hΓ
      intro i hi
      rcases Finset.mem_union.mp (vecSupp_sub_subset a' b' hi) with h1 | h2
      · exact ha (vecSupp_smul_subset _ a h1)
      · exact hb (vecSupp_smul_subset _ b h2)
    have hk1 := abs_le.mp (hkey (a' + b') hsp_add)
    have hk2 := abs_le.mp (hkey (a' - b') hsp_sub)
    have hq_pol : l2Dot (Φ.mulVec a') (Φ.mulVec b') - l2Dot a' b' =
        ((l2Dot (Φ.mulVec (a' + b')) (Φ.mulVec (a' + b')) - l2Dot (a' + b') (a' + b')) -
         (l2Dot (Φ.mulVec (a' - b')) (Φ.mulVec (a' - b')) - l2Dot (a' - b') (a' - b'))) / 4 := by
      rw [l2Dot_self, l2Dot_self, l2Dot_self, l2Dot_self,
        Matrix.mulVec_add, Matrix.mulVec_sub,
        l2NormSq_add, l2NormSq_sub, l2NormSq_add, l2NormSq_sub]
      ring
    have hsum_eq : l2NormSq (a' + b') + l2NormSq (a' - b') = 4 := by
      rw [l2NormSq_add, l2NormSq_sub, hna', hnb']; ring
    have habs' : |l2Dot (Φ.mulVec a') (Φ.mulVec b') - l2Dot a' b'| ≤ (2.03 : ℝ) * ε := by
      have hmul : (2.03 : ℝ) * ε * l2NormSq (a' + b') + (2.03 : ℝ) * ε * l2NormSq (a' - b') =
          4 * ((2.03 : ℝ) * ε) := by
        rw [← mul_add, hsum_eq]; ring
      rw [hq_pol]
      refine abs_le.mpr ⟨?_, ?_⟩ <;> linarith
    have hscale : l2Dot (Φ.mulVec a) (Φ.mulVec b) - l2Dot a b =
        l2Norm a * l2Norm b * (l2Dot (Φ.mulVec a') (Φ.mulVec b') - l2Dot a' b') := by
      simp only [a', b', Matrix.mulVec_smul, l2Dot_smul_left, l2Dot_smul_right]
      field_simp
    rw [hscale, abs_mul, abs_of_nonneg (mul_nonneg hna.le hnb.le)]
    have := mul_le_mul_of_nonneg_left habs' (mul_nonneg hna.le hnb.le)
    linarith
  have hsq : (l2Norm w) ^ 2 ≤ (2.03 : ℝ) * ε * l2Norm v * l2Norm w := by
    calc (l2Norm w) ^ 2 = l2Dot w w := by rw [l2Norm_sq, l2Dot_self]
      _ = l2Dot (restrictVec I (Φ.transpose.mulVec (Φ.mulVec v))) w -
          l2Dot (restrictVec I v) w := l2Dot_sub_left _ _ w
      _ = l2Dot (Φ.transpose.mulVec (Φ.mulVec v)) w - l2Dot v w := by
          rw [l2Dot_restrict_left, l2Dot_restrict_left,
            restrictVec_eq_self_of_supp_subset hw_supp]
      _ = l2Dot (Φ.mulVec v) (Φ.mulVec w) - l2Dot v w := by
          rw [l2Dot_mulVec_transpose]
      _ ≤ |l2Dot (Φ.mulVec v) (Φ.mulVec w) - l2Dot v w| := le_abs_self _
      _ ≤ (2.03 : ℝ) * ε * l2Norm v * l2Norm w := hbilin v w hv_Γ hw_Γ
  by_cases hw : l2Norm w = 0
  · rw [hw]; exact mul_nonneg (by linarith [hric.1]) (l2Norm_nonneg v)
  · have hpos : 0 < l2Norm w := lt_of_le_of_ne (l2Norm_nonneg w) (Ne.symm hw)
    nlinarith

-- Theorem 1.1 (Candès–Tao L1 recovery under RIC(3n, 0.2)) helpers

private lemma tail_block_l2_le {d n : ℕ} (hn : 0 < n) (h : Fin d → ℝ)
    {A B : Finset (Fin d)} (hA : A.card = n) (hB : B.card ≤ n)
    (hord : ∀ i ∈ A, ∀ j ∈ B, |h j| ≤ |h i|) :
    l2Norm (restrictVec B h) ≤ (∑ i ∈ A, |h i|) / Real.sqrt (n : ℝ) := by
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hpoint : ∀ j ∈ B, |h j| ≤ (∑ i ∈ A, |h i|) / (n : ℝ) := by
    intro j hj
    have hsum : (n : ℝ) * |h j| ≤ ∑ i ∈ A, |h i| := by
      calc (n : ℝ) * |h j| = (A.card : ℝ) * |h j| := by rw [hA]
        _ = ∑ _i ∈ A, |h j| := by simp
        _ ≤ ∑ i ∈ A, |h i| := Finset.sum_le_sum (fun i hi => hord i hi j hj)
    exact (le_div_iff₀ hnR).mpr (by linarith)
  have hsq : l2NormSq (restrictVec B h) ≤ ((∑ i ∈ A, |h i|) / Real.sqrt (n : ℝ)) ^ 2 := by
    rw [l2NormSq_restrict, div_pow, Real.sq_sqrt hnR.le]
    have hsum_nonneg : 0 ≤ ∑ i ∈ A, |h i| := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
    calc ∑ j ∈ B, (h j) ^ 2
        ≤ ∑ _j ∈ B, ((∑ i ∈ A, |h i|) / (n : ℝ)) ^ 2 := by
          refine Finset.sum_le_sum (fun j hj => ?_)
          have hp := hpoint j hj
          have := sq_le_sq' (by linarith [abs_nonneg (h j), div_nonneg hsum_nonneg hnR.le]) hp
          simpa [sq_abs] using this
      _ = (B.card : ℝ) * ((∑ i ∈ A, |h i|) / (n : ℝ)) ^ 2 := by simp
      _ ≤ (n : ℝ) * ((∑ i ∈ A, |h i|) / (n : ℝ)) ^ 2 :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hB) (sq_nonneg _)
      _ = (∑ i ∈ A, |h i|) ^ 2 / (n : ℝ) := by field_simp
  unfold l2Norm
  rw [← Real.sqrt_sq (div_nonneg (Finset.sum_nonneg (fun _ _ => abs_nonneg _)) (Real.sqrt_nonneg _))]
  exact Real.sqrt_le_sqrt hsq

private lemma tail_sum_l2_le {d n : ℕ} (hn : 0 < n) (h : Fin d → ℝ) :
    ∀ (k : ℕ) (S : Finset (Fin d)), S.card ≤ k →
      ∃ blocks : List (Finset (Fin d)),
        (∀ B ∈ blocks, B.card ≤ n) ∧
        (∀ B ∈ blocks, B ⊆ S) ∧
        blocks.Pairwise Disjoint ∧
        (∀ i : Fin d, i ∈ S → ∃ B ∈ blocks, i ∈ B) ∧
        (match blocks with
         | [] => True
         | _ :: rest =>
             (rest.map (fun B => l2Norm (restrictVec B h))).sum ≤
               (∑ i ∈ S, |h i|) / Real.sqrt (n : ℝ))
  | k, S, hcard => by
    by_cases hle : S.card ≤ n
    · refine ⟨[S], ?_, ?_, ?_, ?_, ?_⟩
      · simpa
      · simp
      · simp
      · intro i hi; exact ⟨S, by simp, hi⟩
      · simp only [List.map_nil, List.sum_nil]
        exact div_nonneg (Finset.sum_nonneg (fun _ _ => abs_nonneg _)) (Real.sqrt_nonneg _)
    · have hnle : n ≤ S.card := Nat.le_of_not_le hle
      rcases exists_top_subset (fun i => |h i|) S n hnle with ⟨T₁, hT₁sub, hT₁card, hT₁max⟩
      set S' : Finset (Fin d) := S \ T₁
      have hS'_lt : S'.card < k := by
        have hsc : (S \ T₁).card + T₁.card = S.card := Finset.card_sdiff_add_card_eq_card hT₁sub
        rw [hT₁card] at hsc
        show (S \ T₁).card < k
        omega
      rcases tail_sum_l2_le hn h (k - 1) S' (by omega) with
        ⟨blocks', hBcard, hBsub, hBdisj, hBcov, hBsum⟩
      refine ⟨T₁ :: blocks', ?_, ?_, ?_, ?_, ?_⟩
      · intro B hB
        rcases List.mem_cons.mp hB with rfl | hB'
        · exact hT₁card.le
        · exact hBcard B hB'
      · intro B hB
        rcases List.mem_cons.mp hB with rfl | hB'
        · exact hT₁sub
        · exact Finset.Subset.trans (hBsub B hB') Finset.sdiff_subset
      · rw [List.pairwise_cons]
        refine ⟨?_, hBdisj⟩
        intro B hB
        exact Finset.disjoint_left.mpr (fun x hxT hxB =>
          (Finset.mem_sdiff.mp (hBsub B hB hxB)).2 hxT)
      · intro i hi
        by_cases hiT : i ∈ T₁
        · exact ⟨T₁, by simp, hiT⟩
        · rcases hBcov i (Finset.mem_sdiff.mpr ⟨hi, hiT⟩) with ⟨B, hB, hiB⟩
          exact ⟨B, List.mem_cons_of_mem _ hB, hiB⟩
      · cases blocks' with
        | nil =>
          simp only [List.map_nil, List.sum_nil]
          exact div_nonneg (Finset.sum_nonneg (fun _ _ => abs_nonneg _)) (Real.sqrt_nonneg _)
        | cons T₂ rest =>
          simp only [List.map_cons, List.sum_cons]
          have hT₂card : T₂.card ≤ n := hBcard T₂ (by simp)
          have hT₂sub : T₂ ⊆ S' := hBsub T₂ (by simp)
          have hord : ∀ i ∈ T₁, ∀ j ∈ T₂, |h j| ≤ |h i| := by
            intro i hi j hj
            have hjS' := Finset.mem_sdiff.mp (hT₂sub hj)
            exact hT₁max i hi j hjS'.1 hjS'.2
          have hT₂le : l2Norm (restrictVec T₂ h) ≤ (∑ i ∈ T₁, |h i|) / Real.sqrt (n : ℝ) :=
            tail_block_l2_le hn h hT₁card hT₂card hord
          have hsum_split : ∑ i ∈ S, |h i| = ∑ i ∈ S', |h i| + ∑ i ∈ T₁, |h i| :=
            (Finset.sum_sdiff hT₁sub).symm
          rw [hsum_split, add_div]
          linarith
termination_by k => k

private lemma cando_tao_l1_recovery {N d n : ℕ} {Φ : Matrix (Fin N) (Fin d) ℝ}
    (hric : IsRIC Φ (3 * n) (0.2 : ℝ))
    {x : Fin d → ℝ} (hx : IsSparse n x) :
    (∀ u : Fin d → ℝ, Φ.mulVec u = Φ.mulVec x → l1Norm x ≤ l1Norm u) ∧
    (∀ u : Fin d → ℝ, Φ.mulVec u = Φ.mulVec x → l1Norm u = l1Norm x → u = x) := by
  have hmain : ∀ u : Fin d → ℝ, Φ.mulVec u = Φ.mulVec x → l1Norm u ≤ l1Norm x → u = x := by
    intro u hmeas hl1
    by_cases hn0 : n = 0
    · subst hn0
      have hx0 : x = 0 := by
        have hc : (vecSupp x).card = 0 := Nat.le_zero.mp hx
        have hempty := Finset.card_eq_zero.mp hc
        funext i
        by_contra hxi
        have : i ∈ vecSupp x := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hxi⟩
        rw [hempty] at this; simp at this
      rw [hx0] at hl1 ⊢
      have hu0 : l1Norm u = 0 := le_antisymm (by simpa [l1Norm] using hl1)
        (Finset.sum_nonneg (fun _ _ => abs_nonneg _))
      funext i
      exact abs_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => abs_nonneg _)).mp
        hu0 i (Finset.mem_univ i))
    have hn : 0 < n := Nat.pos_of_ne_zero hn0
    set T₀ : Finset (Fin d) := vecSupp x
    set h : Fin d → ℝ := u - x
    have hΦh : Φ.mulVec h = 0 := by rw [Matrix.mulVec_sub, hmeas, sub_self]
    have hcone : ∑ i ∈ T₀ᶜ, |h i| ≤ ∑ i ∈ T₀, |h i| := by
      have hdecomp_u : l1Norm u = ∑ i ∈ T₀, |u i| + ∑ i ∈ T₀ᶜ, |u i| :=
        (Finset.sum_add_sum_compl T₀ (fun i => |u i|)).symm
      have hdecomp_x : l1Norm x = ∑ i ∈ T₀, |x i| := by
        have hdx : ∑ i ∈ T₀, |x i| + ∑ i ∈ T₀ᶜ, |x i| = l1Norm x :=
          Finset.sum_add_sum_compl T₀ (fun i => |x i|)
        have hc0 : ∑ i ∈ T₀ᶜ, |x i| = 0 := by
          refine Finset.sum_eq_zero (fun i hi => ?_)
          simp only [Finset.mem_compl, T₀, vecSupp, Finset.mem_filter, Finset.mem_univ,
            true_and, not_not] at hi
          simp [hi]
        rw [hc0, add_zero] at hdx
        exact hdx.symm
      have hc_eq : ∑ i ∈ T₀ᶜ, |h i| = ∑ i ∈ T₀ᶜ, |u i| := by
        refine Finset.sum_congr rfl (fun i hi => ?_)
        simp only [Finset.mem_compl, T₀, vecSupp, Finset.mem_filter, Finset.mem_univ,
          true_and, not_not] at hi
        simp [h, hi]
      have htri : ∑ i ∈ T₀, |x i| - ∑ i ∈ T₀, |u i| ≤ ∑ i ∈ T₀, |h i| := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_le_sum (fun i _ => ?_)
        have := abs_sub_abs_le_abs_sub (x i) (u i)
        rw [abs_sub_comm] at this
        simpa [h, Pi.sub_apply] using this
      linarith
    rcases tail_sum_l2_le hn h T₀ᶜ.card T₀ᶜ le_rfl with
      ⟨blocks, hBcard, hBsub, hBdisj, hBcov, hBsum⟩
    cases blocks with
    | nil =>
      have hT₀c_empty : T₀ᶜ = ∅ := by
        ext i; simp only [Finset.notMem_empty, iff_false]
        intro hi; rcases hBcov i hi with ⟨_, hmem, _⟩; simp at hmem
      have hh_supp : IsSparse (3 * n) h := by
        have hsub : vecSupp h ⊆ T₀ := fun i _ => by
          by_contra hni
          have : i ∈ T₀ᶜ := Finset.mem_compl.mpr hni
          rw [hT₀c_empty] at this; simp at this
        calc (vecSupp h).card ≤ T₀.card := Finset.card_le_card hsub
          _ ≤ n := hx
          _ ≤ 3 * n := by omega
      have hlo := (hric.2.2 h hh_supp).1
      rw [hΦh, (l2Norm_eq_zero_iff 0).mpr rfl] at hlo
      have hh0 : l2Norm h = 0 := le_antisymm (by linarith) (l2Norm_nonneg h)
      exact sub_eq_zero.mp ((l2Norm_eq_zero_iff h).mp hh0)
    | cons T₁ rest =>
      set T₀₁ : Finset (Fin d) := T₀ ∪ T₁
      have hT₁card : T₁.card ≤ n := hBcard T₁ (by simp)
      have hT₁sub : T₁ ⊆ T₀ᶜ := hBsub T₁ (by simp)
      have hsum_vec : h = restrictVec T₀₁ h +
          (rest.map (fun B => restrictVec B h)).sum := by
        have hdisj_list : (T₁ :: rest).Pairwise Disjoint := hBdisj
        have hpw_rest : rest.Pairwise Disjoint := (List.pairwise_cons.mp hdisj_list).2
        have hsum_at : ∀ (L : List (Finset (Fin d))) (i : Fin d),
            L.Pairwise Disjoint →
            ((L.map (fun B => restrictVec B h)).sum) i =
              if ∃ B ∈ L, i ∈ B then h i else 0 := by
          intro L i hpw
          induction L with
          | nil => simp
          | cons B bs ih =>
            have hpw' := List.pairwise_cons.mp hpw
            rw [List.map_cons, List.sum_cons, Pi.add_apply, ih hpw'.2]
            by_cases hiB : i ∈ B
            · have hnot : ¬ ∃ B' ∈ bs, i ∈ B' := by
                rintro ⟨B', hB', hiB'⟩
                exact Finset.disjoint_left.mp (hpw'.1 B' hB') hiB hiB'
              simp [restrictVec, hiB, hnot]
            · simp [restrictVec, hiB]
        funext i
        rw [Pi.add_apply, hsum_at rest i hpw_rest]
        by_cases hi01 : i ∈ T₀₁
        · have hnot : ¬ ∃ B ∈ rest, i ∈ B := by
            rintro ⟨B, hB, hiB⟩
            rcases Finset.mem_union.mp hi01 with hi0 | hi1
            · exact (Finset.mem_compl.mp (hBsub B (List.mem_cons_of_mem _ hB) hiB)) hi0
            · exact Finset.disjoint_left.mp ((List.pairwise_cons.mp hBdisj).1 B hB) hi1 hiB
          simp [restrictVec, hi01, hnot]
        · have hi0c : i ∈ T₀ᶜ := Finset.mem_compl.mpr (fun hi0 => hi01 (Finset.mem_union_left _ hi0))
          have hni1 : i ∉ T₁ := fun hi1 => hi01 (Finset.mem_union_right _ hi1)
          rcases hBcov i hi0c with ⟨B, hB, hiB⟩
          have hBrest : B ∈ rest := (List.mem_cons.mp hB).resolve_left (fun heq => hni1 (heq ▸ hiB))
          have hex : ∃ B ∈ rest, i ∈ B := ⟨B, hBrest, hiB⟩
          simp [restrictVec, hi01, hex]
      have hmul_sum : ∀ L : List (Finset (Fin d)),
          Φ.mulVec ((L.map (fun B => restrictVec B h)).sum) =
            (L.map (fun B => Φ.mulVec (restrictVec B h))).sum := by
        intro L
        induction L with
        | nil => simp [Matrix.mulVec_zero]
        | cons B bs ih =>
          rw [List.map_cons, List.sum_cons, Matrix.mulVec_add, ih, List.map_cons, List.sum_cons]
      have hΦ_eq : Φ.mulVec (restrictVec T₀₁ h) =
          -(rest.map (fun B => Φ.mulVec (restrictVec B h))).sum := by
        have h1 : Φ.mulVec (restrictVec T₀₁ h) +
            (rest.map (fun B => Φ.mulVec (restrictVec B h))).sum = 0 := by
          rw [← hmul_sum, ← Matrix.mulVec_add, ← hsum_vec, hΦh]
        exact eq_neg_of_add_eq_zero_left h1
      have hdot_sum : ∀ L : List (Finset (Fin d)),
          l2Dot (Φ.mulVec (restrictVec T₀₁ h))
            ((L.map (fun B => Φ.mulVec (restrictVec B h))).sum) =
          (L.map (fun B => l2Dot (Φ.mulVec (restrictVec T₀₁ h))
            (Φ.mulVec (restrictVec B h)))).sum := by
        intro L
        induction L with
        | nil => simp [l2Dot_zero_right]
        | cons B bs ih =>
          rw [List.map_cons, List.sum_cons, l2Dot_add_right, ih, List.map_cons, List.sum_cons]
      have hT₀₁_card : T₀₁.card ≤ 2 * n := by
        calc T₀₁.card ≤ T₀.card + T₁.card := Finset.card_union_le T₀ T₁
          _ ≤ n + n := Nat.add_le_add hx hT₁card
          _ = 2 * n := by omega
      have hsq_lo : (0.64 : ℝ) * (l2Norm (restrictVec T₀₁ h)) ^ 2 ≤
          l2NormSq (Φ.mulVec (restrictVec T₀₁ h)) := by
        have hlo := (hric.2.2 (restrictVec T₀₁ h)
          (le_trans (Finset.card_le_card (vecSupp_restrict_subset T₀₁ h)) (by omega))).1
        have hsq := sq_le_sq'
          (by linarith [l2Norm_nonneg (Φ.mulVec (restrictVec T₀₁ h)), l2Norm_nonneg (restrictVec T₀₁ h)]) hlo
        rw [l2Norm_sq, mul_pow] at hsq
        norm_num at hsq ⊢
        exact hsq
      have hterm_le : ∀ B ∈ rest,
          |l2Dot (Φ.mulVec (restrictVec T₀₁ h)) (Φ.mulVec (restrictVec B h))| ≤
            (0.4 : ℝ) * l2Norm (restrictVec T₀₁ h) * l2Norm (restrictVec B h) := by
        intro B hB
        have hBmem : B ∈ T₁ :: rest := List.mem_cons_of_mem _ hB
        have hdisj_B : Disjoint T₀₁ B := by
          refine Finset.disjoint_union_left.mpr ⟨?_, ?_⟩
          · exact Finset.disjoint_left.mpr (fun i hi0 hiB =>
              (Finset.mem_compl.mp (hBsub B hBmem hiB)) hi0)
          · exact (List.pairwise_cons.mp hBdisj).1 B hB
        have hdisj_supp : Disjoint (vecSupp (restrictVec T₀₁ h)) (vecSupp (restrictVec B h)) :=
          hdisj_B.mono (vecSupp_restrict_subset T₀₁ h) (vecSupp_restrict_subset B h)
        have hcard_u : (vecSupp (restrictVec T₀₁ h) ∪ vecSupp (restrictVec B h)).card ≤ 3 * n := by
          calc (vecSupp (restrictVec T₀₁ h) ∪ vecSupp (restrictVec B h)).card
              ≤ T₀₁.card + B.card :=
                le_trans (Finset.card_le_card (Finset.union_subset_union
                  (vecSupp_restrict_subset T₀₁ h) (vecSupp_restrict_subset B h)))
                  (Finset.card_union_le T₀₁ B)
            _ ≤ 2 * n + n := Nat.add_le_add hT₀₁_card (hBcard B hBmem)
            _ = 3 * n := by omega
        have hd := ric_disjoint_dot_le hric hdisj_supp hcard_u
        linarith
      have hlist_le : ∀ L : List (Finset (Fin d)),
          (∀ B ∈ L, |l2Dot (Φ.mulVec (restrictVec T₀₁ h)) (Φ.mulVec (restrictVec B h))| ≤
            (0.4 : ℝ) * l2Norm (restrictVec T₀₁ h) * l2Norm (restrictVec B h)) →
          -(L.map (fun B => l2Dot (Φ.mulVec (restrictVec T₀₁ h))
            (Φ.mulVec (restrictVec B h)))).sum ≤
          (0.4 : ℝ) * l2Norm (restrictVec T₀₁ h) *
            (L.map (fun B => l2Norm (restrictVec B h))).sum := by
        intro L hL
        induction L with
        | nil => simp
        | cons B bs ih =>
          simp only [List.map_cons, List.sum_cons]
          have hb := abs_le.mp (hL B (by simp))
          have hbs := ih (fun B' hB' => hL B' (List.mem_cons_of_mem _ hB'))
          linarith
      have hsq_hi : l2NormSq (Φ.mulVec (restrictVec T₀₁ h)) ≤
          (0.4 : ℝ) * l2Norm (restrictVec T₀₁ h) *
            (rest.map (fun B => l2Norm (restrictVec B h))).sum := by
        calc l2NormSq (Φ.mulVec (restrictVec T₀₁ h))
            = l2Dot (Φ.mulVec (restrictVec T₀₁ h)) (Φ.mulVec (restrictVec T₀₁ h)) :=
              (l2Dot_self _).symm
          _ = l2Dot (Φ.mulVec (restrictVec T₀₁ h))
                (-(rest.map (fun B => Φ.mulVec (restrictVec B h))).sum) := by rw [← hΦ_eq]
          _ = -(rest.map (fun B => l2Dot (Φ.mulVec (restrictVec T₀₁ h))
                (Φ.mulVec (restrictVec B h)))).sum := by rw [l2Dot_neg_right, hdot_sum]
          _ ≤ (0.4 : ℝ) * l2Norm (restrictVec T₀₁ h) *
                (rest.map (fun B => l2Norm (restrictVec B h))).sum := hlist_le rest hterm_le
      have htail_le : (rest.map (fun B => l2Norm (restrictVec B h))).sum ≤
          l2Norm (restrictVec T₀₁ h) := by
        have hnR : (0 : ℝ) < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
        calc (rest.map (fun B => l2Norm (restrictVec B h))).sum
            ≤ (∑ i ∈ T₀ᶜ, |h i|) / Real.sqrt (n : ℝ) := hBsum
          _ ≤ (∑ i ∈ T₀, |h i|) / Real.sqrt (n : ℝ) :=
              div_le_div_of_nonneg_right hcone hnR.le
          _ ≤ (Real.sqrt (T₀.card : ℝ) * l2Norm (restrictVec T₀ h)) / Real.sqrt (n : ℝ) :=
              div_le_div_of_nonneg_right (l1_le_sqrt_card_mul_l2 T₀ h) hnR.le
          _ ≤ (Real.sqrt (n : ℝ) * l2Norm (restrictVec T₀ h)) / Real.sqrt (n : ℝ) :=
              div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (Nat.cast_le.mpr hx))
                  (l2Norm_nonneg _)) hnR.le
          _ = l2Norm (restrictVec T₀ h) := by field_simp
          _ ≤ l2Norm (restrictVec T₀₁ h) :=
              l2Norm_restrict_mono Finset.subset_union_left h
      have h01_zero : l2Norm (restrictVec T₀₁ h) = 0 := by
        have : (0.64 : ℝ) * (l2Norm (restrictVec T₀₁ h)) ^ 2 ≤
            (0.4 : ℝ) * (l2Norm (restrictVec T₀₁ h)) ^ 2 := by
          nlinarith [l2Norm_nonneg (restrictVec T₀₁ h)]
        nlinarith [sq_nonneg (l2Norm (restrictVec T₀₁ h)), l2Norm_nonneg (restrictVec T₀₁ h)]
      have htail_zero : (rest.map (fun B => l2Norm (restrictVec B h))).sum = 0 := by
        refine le_antisymm (by linarith) ?_
        have hnonneg : ∀ L : List (Finset (Fin d)),
            0 ≤ (L.map (fun B => l2Norm (restrictVec B h))).sum := by
          intro L; induction L with
          | nil => simp
          | cons B bs ih => simp only [List.map_cons, List.sum_cons]; linarith [l2Norm_nonneg (restrictVec B h)]
        exact hnonneg rest
      have hrest_zero : ∀ B ∈ rest, restrictVec B h = 0 := by
        have haux : ∀ L : List (Finset (Fin d)),
            (L.map (fun B => l2Norm (restrictVec B h))).sum = 0 →
            ∀ B ∈ L, restrictVec B h = 0 := by
          intro L hL B hB
          induction L with
          | nil => simp at hB
          | cons B' bs ih =>
            simp only [List.map_cons, List.sum_cons] at hL
            have hbs_nn : 0 ≤ (bs.map (fun C => l2Norm (restrictVec C h))).sum := by
              clear ih hL B hB B'
              induction bs with
              | nil => simp
              | cons C cs ihc =>
                simp only [List.map_cons, List.sum_cons]
                linarith [l2Norm_nonneg (restrictVec C h)]
            rcases List.mem_cons.mp hB with rfl | hBbs
            · exact (l2Norm_eq_zero_iff _).mp (by linarith [l2Norm_nonneg (restrictVec B h)])
            · exact ih (by linarith [l2Norm_nonneg (restrictVec B' h)]) hBbs
        exact haux rest htail_zero
      have h01_eq : restrictVec T₀₁ h = 0 := (l2Norm_eq_zero_iff _).mp h01_zero
      have hsum_zero : (rest.map (fun B => restrictVec B h)).sum = 0 := by
        have haux : ∀ L : List (Finset (Fin d)),
            (∀ B ∈ L, restrictVec B h = 0) →
            (L.map (fun B => restrictVec B h)).sum = 0 := by
          intro L hL; induction L with
          | nil => simp
          | cons B bs ih =>
            rw [List.map_cons, List.sum_cons, hL B (by simp), zero_add]
            exact ih (fun B' hB' => hL B' (List.mem_cons_of_mem _ hB'))
        exact haux rest hrest_zero
      have hh_eq : h = 0 := by rw [hsum_vec, h01_eq, hsum_zero, add_zero]
      exact sub_eq_zero.mp hh_eq
  refine ⟨?_, ?_⟩
  · intro u hmeas
    by_contra hlt
    push_neg at hlt
    have heq : u = x := hmain u hmeas hlt.le
    rw [heq] at hlt
    exact lt_irrefl _ hlt
  · intro u hmeas hl1
    exact hmain u hmeas hl1.le

-- Lemma 3.7 (Regularization) helper: dyadic bucketing with log = log_2.

private lemma dyadic_bucket_exists (k₀ : ℕ) (M : ℝ) (hM : 0 < M) (v : ℝ)
    (hv_lo : (2 : ℝ) ^ (-(k₀ : ℤ)) * M < v) (hv_hi : v ≤ M) :
    ∃ k < k₀, (2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) * M < v ∧ v ≤ (2 : ℝ) ^ (-(k : ℤ)) * M := by
  induction k₀ with
  | zero =>
    simp at hv_lo
    linarith
  | succ k ih =>
    by_cases hgt : (2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) * M < v ∧ v ≤ (2 : ℝ) ^ (-(k : ℤ)) * M
    · exact ⟨k, Nat.lt_succ_self k, hgt⟩
    · have hv_gt : (2 : ℝ) ^ (-(k : ℤ)) * M < v := by
        by_contra hle
        push_neg at hle
        exact hgt ⟨hv_lo, hle⟩
      rcases ih hv_gt with ⟨j, hj, hjb⟩
      exact ⟨j, Nat.lt_succ_of_lt hj, hjb⟩

private lemma regularization_lemma {m : ℕ} (hm : 1 < m) (y : Fin m → ℝ) :
    ∃ A : Finset (Fin m),
      IsComparable y A ∧
      (1 / ((2.5 : ℝ) * Real.sqrt (Real.logb 2 (m : ℝ)))) * l2Norm y ≤
        l2Norm (restrictVec A y) := by
  by_cases hy : y = 0
  · refine ⟨∅, by simp [IsComparable], ?_⟩
    simp [hy, l2Norm, l2NormSq, restrictVec]
  set M : ℝ := l2Norm y
  have hM : 0 < M := l2Norm_pos_of_ne_zero hy
  have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hL_ge : (1 : ℝ) ≤ Real.logb 2 (m : ℝ) := by
    calc (1 : ℝ) = Real.logb 2 2 := by rw [Real.logb_self_eq_one (by norm_num)]
      _ ≤ Real.logb 2 (m : ℝ) := Real.logb_le_logb_of_le (by norm_num) (by norm_num) hm2
  set k₀ : ℕ := Nat.ceil (Real.logb 2 (m : ℝ))
  have hk₀_pos : 0 < k₀ := Nat.ceil_pos.mpr (by linarith)
  have hk₀_ge : Real.logb 2 (m : ℝ) ≤ (k₀ : ℝ) := Nat.le_ceil _
  have hk₀_le : (k₀ : ℝ) ≤ 2 * Real.logb 2 (m : ℝ) := by
    have hlt : (k₀ : ℝ) < Real.logb 2 (m : ℝ) + 1 := Nat.ceil_lt_add_one (by linarith)
    linarith
  have hpow_ge : (m : ℝ) ≤ (2 : ℝ) ^ k₀ := by
    calc (m : ℝ) = (2 : ℝ) ^ (Real.logb 2 (m : ℝ)) :=
          (Real.rpow_logb (by norm_num) (by norm_num) (by linarith)).symm
      _ ≤ (2 : ℝ) ^ (k₀ : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hk₀_ge
      _ = (2 : ℝ) ^ k₀ := Real.rpow_natCast 2 k₀
  let bucket : ℕ → Finset (Fin m) := fun k =>
    Finset.univ.filter (fun i =>
      (2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) * M < |y i| ∧ |y i| ≤ (2 : ℝ) ^ (-(k : ℤ)) * M)
  have hcomp : ∀ k : ℕ, IsComparable y (bucket k) := by
    intro k i hi j hj
    have hi' := (Finset.mem_filter.mp hi).2
    have hj' := (Finset.mem_filter.mp hj).2
    have h2eq : (2 : ℝ) ^ (-(k : ℤ)) = 2 * (2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) := by
      rw [show -((k + 1 : ℕ) : ℤ) = -(k : ℤ) - 1 by omega, zpow_sub_one₀ (by norm_num : (2 : ℝ) ≠ 0)]
      ring
    rw [h2eq] at hi'
    linarith
  have hdisj : Set.PairwiseDisjoint (Finset.range k₀ : Set ℕ) bucket := by
    intro a _ b _ hab
    refine Finset.disjoint_left.mpr (fun i hia hib => ?_)
    have ha' := (Finset.mem_filter.mp hia).2
    have hb' := (Finset.mem_filter.mp hib).2
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · have hexp : -(b : ℤ) ≤ -((a + 1 : ℕ) : ℤ) := by omega
      have hpow : (2 : ℝ) ^ (-(b : ℤ)) ≤ (2 : ℝ) ^ (-((a + 1 : ℕ) : ℤ)) :=
        zpow_le_zpow_right₀ (by norm_num) hexp
      nlinarith
    · have hexp : -(a : ℤ) ≤ -((b + 1 : ℕ) : ℤ) := by omega
      have hpow : (2 : ℝ) ^ (-(a : ℤ)) ≤ (2 : ℝ) ^ (-((b + 1 : ℕ) : ℤ)) :=
        zpow_le_zpow_right₀ (by norm_num) hexp
      nlinarith
  set U : Finset (Fin m) := (Finset.range k₀).biUnion bucket
  have htail : ∀ i ∈ Uᶜ, |y i| ≤ M / (m : ℝ) := by
    intro i hi
    have hi_le : |y i| ≤ (2 : ℝ) ^ (-(k₀ : ℤ)) * M := by
      by_contra hgt
      push_neg at hgt
      rcases dyadic_bucket_exists k₀ M hM |y i| hgt (abs_coord_le_l2Norm y i) with ⟨k, hk, hkb⟩
      have hmem : i ∈ U := Finset.mem_biUnion.mpr
        ⟨k, Finset.mem_range.mpr hk, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hkb⟩⟩
      exact (Finset.mem_compl.mp hi) hmem
    have hzpow : (2 : ℝ) ^ (-(k₀ : ℤ)) ≤ 1 / (m : ℝ) := by
      rw [zpow_neg, zpow_natCast, one_div]
      exact inv_anti₀ (by linarith) hpow_ge
    calc |y i| ≤ (2 : ℝ) ^ (-(k₀ : ℤ)) * M := hi_le
      _ ≤ (1 / (m : ℝ)) * M := mul_le_mul_of_nonneg_right hzpow hM.le
      _ = M / (m : ℝ) := by ring
  have htail_sq : ∑ i ∈ Uᶜ, (y i) ^ 2 ≤ M ^ 2 / 2 := by
    calc ∑ i ∈ Uᶜ, (y i) ^ 2
        ≤ ∑ _i ∈ Uᶜ, (M / (m : ℝ)) ^ 2 := by
          refine Finset.sum_le_sum (fun i hi => ?_)
          have := sq_le_sq' (by linarith [abs_nonneg (y i), div_nonneg hM.le (show (0 : ℝ) ≤ m by linarith)])
            (htail i hi)
          simpa [sq_abs] using this
      _ = (Uᶜ.card : ℝ) * (M / (m : ℝ)) ^ 2 := by simp
      _ ≤ (m : ℝ) * (M / (m : ℝ)) ^ 2 := by
          have hc : Uᶜ.card ≤ m := by
            simpa using Finset.card_le_univ Uᶜ
          exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) (sq_nonneg _)
      _ = M ^ 2 / (m : ℝ) := by field_simp
      _ ≤ M ^ 2 / 2 := div_le_div_of_nonneg_left (sq_nonneg M) (by norm_num) hm2
  have hsum_U : ∑ k ∈ Finset.range k₀, ∑ i ∈ bucket k, (y i) ^ 2 ≥ M ^ 2 / 2 := by
    have h1 : ∑ k ∈ Finset.range k₀, ∑ i ∈ bucket k, (y i) ^ 2 = ∑ i ∈ U, (y i) ^ 2 :=
      (Finset.sum_biUnion hdisj).symm
    have h2 : ∑ i ∈ U, (y i) ^ 2 + ∑ i ∈ Uᶜ, (y i) ^ 2 = M ^ 2 := by
      rw [Finset.sum_add_sum_compl, ← l2NormSq, ← l2Norm_sq]
    linarith
  have hex : ∃ k ∈ Finset.range k₀, M ^ 2 / (2 * (k₀ : ℝ)) ≤ ∑ i ∈ bucket k, (y i) ^ 2 := by
    by_contra hall
    push_neg at hall
    have hlt : ∑ k ∈ Finset.range k₀, ∑ i ∈ bucket k, (y i) ^ 2 <
        ∑ _k ∈ Finset.range k₀, (M ^ 2 / (2 * (k₀ : ℝ))) :=
      Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr hk₀_pos.ne') hall
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hlt
    have heq : (k₀ : ℝ) * (M ^ 2 / (2 * (k₀ : ℝ))) = M ^ 2 / 2 := by
      have hk0ne : (k₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk₀_pos.ne'
      field_simp
    linarith
  rcases hex with ⟨k, _, hk_sq⟩
  refine ⟨bucket k, hcomp k, ?_⟩
  have hconst_sq : (1 / ((2.5 : ℝ) * Real.sqrt (Real.logb 2 (m : ℝ)))) ^ 2 * M ^ 2 ≤
      M ^ 2 / (2 * (k₀ : ℝ)) := by
    rw [div_pow, one_pow, mul_pow, Real.sq_sqrt (by linarith)]
    have hk0pos : (0 : ℝ) < (k₀ : ℝ) := Nat.cast_pos.mpr hk₀_pos
    have hden : 2 * (k₀ : ℝ) ≤ (2.5 : ℝ) ^ 2 * Real.logb 2 (m : ℝ) := by linarith
    have hinv : 1 / ((2.5 : ℝ) ^ 2 * Real.logb 2 (m : ℝ)) ≤ 1 / (2 * (k₀ : ℝ)) :=
      div_le_div_of_nonneg_left (by norm_num) (by linarith) hden
    have hmul := mul_le_mul_of_nonneg_right hinv (sq_nonneg M)
    have hr : 1 / (2 * (k₀ : ℝ)) * M ^ 2 = M ^ 2 / (2 * (k₀ : ℝ)) := by ring
    rw [hr] at hmul
    exact hmul
  unfold l2Norm
  rw [l2NormSq_restrict]
  have hpos_lhs : 0 ≤ (1 / ((2.5 : ℝ) * Real.sqrt (Real.logb 2 (m : ℝ)))) * M :=
    mul_nonneg (div_nonneg (by norm_num) (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))) hM.le
  rw [← Real.sqrt_sq hpos_lhs, mul_pow]
  exact Real.sqrt_le_sqrt (le_trans hconst_sq hk_sq)

-- Helpers for ROMPIterContext (n ≥ 2, ε ≤ 0.03, Lemma 3.3 - 3.8)

private lemma iter_n_ge_two {N d n : ℕ} {Φ : Matrix (Fin N) (Fin d) ℝ} {ε : ℝ}
    {v : Fin d → ℝ} {I : Finset (Fin d)} {r : Fin N → ℝ} {J J₀ : Finset (Fin d)}
    (hctx : ROMPIterContext n Φ ε v I r J J₀) : 2 ≤ n := by
  have hε0 : 0 < ε := hctx.2.1.1
  rw [hctx.1] at hε0
  have hsqrt : 0 < Real.sqrt (Real.logb 2 (n : ℝ)) := by
    by_contra hle
    push_neg at hle
    have hz : Real.sqrt (Real.logb 2 (n : ℝ)) = 0 := le_antisymm hle (Real.sqrt_nonneg _)
    rw [hz, div_zero] at hε0
    exact lt_irrefl 0 hε0
  have hlog : 0 < Real.logb 2 (n : ℝ) := Real.sqrt_pos.mp hsqrt
  by_contra hlt
  push_neg at hlt
  interval_cases n
  · simp at hlog
  · simp at hlog

private lemma iter_eps_le {N d n : ℕ} {Φ : Matrix (Fin N) (Fin d) ℝ} {ε : ℝ}
    {v : Fin d → ℝ} {I : Finset (Fin d)} {r : Fin N → ℝ} {J J₀ : Finset (Fin d)}
    (hctx : ROMPIterContext n Φ ε v I r J J₀) : ε ≤ (0.03 : ℝ) := by
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast iter_n_ge_two hctx
  have hlog_ge : (1 : ℝ) ≤ Real.logb 2 (n : ℝ) := by
    calc (1 : ℝ) = Real.logb 2 2 := by rw [Real.logb_self_eq_one (by norm_num)]
      _ ≤ Real.logb 2 (n : ℝ) := Real.logb_le_logb_of_le (by norm_num) (by norm_num) hn2
  have hsqrt_ge : (1 : ℝ) ≤ Real.sqrt (Real.logb 2 (n : ℝ)) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hlog_ge
  rw [hctx.1]
  exact div_le_self (by norm_num) hsqrt_ge

-- Orthogonal complement in ℝ^N with respect to the standard inner product.
def l2Orth {N : ℕ} (L : Submodule ℝ (Fin N → ℝ)) : Submodule ℝ (Fin N → ℝ) where
  carrier := { y | ∀ z ∈ L, l2Dot y z = 0 }
  add_mem' := by
    intro a b ha hb z hz
    rw [l2Dot_add_left, ha z hz, hb z hz, add_zero]
  zero_mem' := fun z _ => l2Dot_zero_left z
  smul_mem' := by
    intro c a ha z hz
    rw [l2Dot_smul_left, ha z hz, mul_zero]

-- Lemma 3.3 (Residual): r = P_E x where E = F^⊥ ∩ H.
private lemma residual_eq_proj_E {N d : ℕ} (Φ : Matrix (Fin N) (Fin d) ℝ)
    (v : Fin d → ℝ) (I : Finset (Fin d)) (r : Fin N → ℝ)
    (hr : IsUpdateResidual Φ (Φ.mulVec v) I r) :
    IsOrthProj (l2Orth (colRange Φ I) ⊓ colRange Φ (vecSupp v ∪ I)) (Φ.mulVec v) r := by
  rcases (isUpdateResidual_iff_orthProj Φ (Φ.mulVec v) I r).mp hr with ⟨p, hp, rfl⟩
  have hxH : Φ.mulVec v ∈ colRange Φ (vecSupp v ∪ I) :=
    ⟨v, Finset.subset_union_left, rfl⟩
  have hpH : p ∈ colRange Φ (vecSupp v ∪ I) :=
    colRange_mono Φ Finset.subset_union_right hp.1
  refine ⟨⟨fun z hz => hp.2 z hz, (colRange Φ (vecSupp v ∪ I)).sub_mem hxH hpH⟩, ?_⟩
  intro z hz
  have hsub : Φ.mulVec v - (Φ.mulVec v - p) = p := by abel
  rw [hsub, l2Dot_comm]
  exact hz.1 p hp.1

-- Lemma 3.4 (Approximation of the residual): ‖x₀ - r‖₂ ≤ 2.2 ε ‖x₀‖₂.
private lemma approx_residual_core {N d n : ℕ} {Φ : Matrix (Fin N) (Fin d) ℝ} {ε : ℝ}
    {v : Fin d → ℝ} {I : Finset (Fin d)} {r : Fin N → ℝ} {J J₀ : Finset (Fin d)}
    (hctx : ROMPIterContext n Φ ε v I r J J₀) :
    l2Norm (Φ.mulVec (restrictVec (vecSupp v \ I) v) - r) ≤
      (2.2 : ℝ) * ε * l2Norm (Φ.mulVec (restrictVec (vecSupp v \ I) v)) := by
  rcases hctx with ⟨_, hric, _, _, hcard, hres, _, _, _⟩
  rcases (isUpdateResidual_iff_orthProj Φ (Φ.mulVec v) I r).mp hres with ⟨p, hp, rfl⟩
  set S : Finset (Fin d) := vecSupp v \ I
  set v₀ : Fin d → ℝ := restrictVec S v
  set x₀ : Fin N → ℝ := Φ.mulVec v₀
  have hdiff_supp : vecSupp (v - v₀) ⊆ I := by
    intro i hi
    have hne : v i - v₀ i ≠ 0 := (Finset.mem_filter.mp hi).2
    by_contra hni
    by_cases hvi : v i = 0
    · have hv₀i : v₀ i = 0 := by simp [v₀, restrictVec, S, hvi]
      exact hne (by simp [hvi, hv₀i])
    · have hmem : i ∈ S := Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ i, hvi⟩, hni⟩
      have hv₀i : v₀ i = v i := by simp [v₀, restrictVec, hmem]
      exact hne (by simp [hv₀i])
  have hxx₀ : Φ.mulVec v - x₀ ∈ colRange Φ I :=
    ⟨v - v₀, hdiff_supp, by rw [Matrix.mulVec_sub]⟩
  have hprojF : IsOrthProj (colRange Φ I) x₀ (x₀ - (Φ.mulVec v - p)) := by
    refine ⟨?_, ?_⟩
    · have heq : x₀ - (Φ.mulVec v - p) = p - (Φ.mulVec v - x₀) := by abel
      rw [heq]
      exact (colRange Φ I).sub_mem hp.1 hxx₀
    · intro z hz
      have heq : x₀ - (x₀ - (Φ.mulVec v - p)) = Φ.mulVec v - p := by abel
      rw [heq]
      exact hp.2 z hz
  have hprojE₀ : IsOrthProj (colRange Φ S) x₀ x₀ :=
    orthProj_of_mem ⟨v₀, vecSupp_restrict_subset S v, rfl⟩
  have hdisj : Disjoint I S := disjoint_sdiff_self_right
  have hunion : I ∪ S = vecSupp v ∪ I := by
    ext i; simp only [S, Finset.mem_union, Finset.mem_sdiff]; tauto
  rw [← hunion] at hcard
  exact ric_proj_op_bound hric hdisj hcard hprojE₀ hprojF

-- Lemma 3.5 (Approximation of the observation): ‖(u₀ - u)|_T‖₂ ≤ 2.4 ε ‖v₀‖₂.
private lemma approx_observation_core {N d n : ℕ} {Φ : Matrix (Fin N) (Fin d) ℝ} {ε : ℝ}
    {v : Fin d → ℝ} {I : Finset (Fin d)} {r : Fin N → ℝ} {J J₀ : Finset (Fin d)}
    (hctx : ROMPIterContext n Φ ε v I r J J₀) {T : Finset (Fin d)} (hT : T.card ≤ 2 * n) :
    l2Norm (restrictVec T
      (Φ.transpose.mulVec (Φ.mulVec (restrictVec (vecSupp v \ I) v)) - Φ.transpose.mulVec r)) ≤
      (2.4 : ℝ) * ε * l2Norm (restrictVec (vecSupp v \ I) v) := by
  have hε_le : ε ≤ (0.03 : ℝ) := iter_eps_le hctx
  have hric := hctx.2.1
  have hv_sp := hctx.2.2.2.1
  set v₀ : Fin d → ℝ := restrictVec (vecSupp v \ I) v
  set x₀ : Fin N → ℝ := Φ.mulVec v₀
  have hv₀_sp : IsSparse (2 * n) v₀ := by
    calc (vecSupp v₀).card ≤ (vecSupp v \ I).card :=
          Finset.card_le_card (vecSupp_restrict_subset _ v)
      _ ≤ (vecSupp v).card := Finset.card_le_card Finset.sdiff_subset
      _ ≤ n := hv_sp
      _ ≤ 2 * n := by omega
  have hmul_sub : Φ.transpose.mulVec x₀ - Φ.transpose.mulVec r = Φ.transpose.mulVec (x₀ - r) :=
    (Matrix.mulVec_sub _ _ _).symm
  rw [hmul_sub]
  have h1 := ric_spectral_norm hric (x₀ - r) hT
  have h2 := approx_residual_core hctx
  have h3 : l2Norm x₀ ≤ (1 + ε) * l2Norm v₀ := (hric.2.2 v₀ hv₀_sp).2
  have hε0 : 0 < ε := hric.1
  have hv₀_nn : 0 ≤ l2Norm v₀ := l2Norm_nonneg v₀
  calc l2Norm (restrictVec T (Φ.transpose.mulVec (x₀ - r)))
      ≤ (1 + ε) * l2Norm (x₀ - r) := h1
    _ ≤ (1 + ε) * ((2.2 : ℝ) * ε * l2Norm x₀) :=
        mul_le_mul_of_nonneg_left h2 (by linarith)
    _ ≤ (1 + ε) * ((2.2 : ℝ) * ε * ((1 + ε) * l2Norm v₀)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left h3 (by linarith)) (by linarith)
    _ = (2.2 : ℝ) * (1 + ε) ^ 2 * ε * l2Norm v₀ := by ring
    _ ≤ (2.4 : ℝ) * ε * l2Norm v₀ := by
        have hcoef : (2.2 : ℝ) * (1 + ε) ^ 2 ≤ (2.4 : ℝ) := by nlinarith
        have hprod : 0 ≤ ε * l2Norm v₀ := mul_nonneg hε0.le hv₀_nn
        nlinarith

-- Lemma 3.6 (Localizing the energy): ‖u|_J‖₂ ≥ 0.8 ‖v₀‖₂.
private lemma localize_energy_core {N d n : ℕ} {Φ : Matrix (Fin N) (Fin d) ℝ} {ε : ℝ}
    {v : Fin d → ℝ} {I : Finset (Fin d)} {r : Fin N → ℝ} {J J₀ : Finset (Fin d)}
    (hctx : ROMPIterContext n Φ ε v I r J J₀) :
    (0.8 : ℝ) * l2Norm (restrictVec (vecSupp v \ I) v) ≤
      l2Norm (restrictVec J (Φ.transpose.mulVec r)) := by
  have hε_le : ε ≤ (0.03 : ℝ) := iter_eps_le hctx
  have hric := hctx.2.1
  have hv_sp := hctx.2.2.2.1
  have hJ := hctx.2.2.2.2.2.2.2.1
  set S : Finset (Fin d) := vecSupp v \ I
  set v₀ : Fin d → ℝ := restrictVec S v
  set u₀ : Fin d → ℝ := Φ.transpose.mulVec (Φ.mulVec v₀)
  set u : Fin d → ℝ := Φ.transpose.mulVec r
  have hS_le : S.card ≤ n := le_trans (Finset.card_le_card Finset.sdiff_subset) hv_sp
  have hS_2n : S.card ≤ 2 * n := by omega
  have hv₀_sp : IsSparse n v₀ := le_trans (Finset.card_le_card (vecSupp_restrict_subset S v)) hS_le
  have hv₀_fix : restrictVec S v₀ = v₀ :=
    restrictVec_eq_self_of_supp_subset (vecSupp_restrict_subset S v)
  have huJ_ge : l2Norm (restrictVec S u) ≤ l2Norm (restrictVec J u) :=
    identify_norm_ge hJ hS_le
  have hloc : l2Norm (restrictVec S u₀ - restrictVec S v₀) ≤ (2.03 : ℝ) * ε * l2Norm v₀ :=
    ric_local_approx_of_le hric hε_le hv₀_sp hS_le
  have hu₀S_ge : (1 - (2.03 : ℝ) * ε) * l2Norm v₀ ≤ l2Norm (restrictVec S u₀) := by
    have htri := l2Norm_sub_ge_rev (restrictVec S u₀) (restrictVec S v₀)
    rw [hv₀_fix] at htri hloc
    linarith
  have hdiff : l2Norm (restrictVec S u₀ - restrictVec S u) ≤ (2.4 : ℝ) * ε * l2Norm v₀ := by
    have hrew : restrictVec S u₀ - restrictVec S u = restrictVec S (u₀ - u) :=
      (restrictVec_sub S u₀ u).symm
    rw [hrew]
    exact approx_observation_core hctx hS_2n
  have huS_ge : l2Norm (restrictVec S u₀) - l2Norm (restrictVec S u₀ - restrictVec S u) ≤
      l2Norm (restrictVec S u) :=
    by
      have htri := l2Norm_sub_ge_rev (restrictVec S u) (restrictVec S u₀)
      have heq : l2Norm (restrictVec S u - restrictVec S u₀) =
          l2Norm (restrictVec S u₀ - restrictVec S u) := by
        have hneg : restrictVec S u - restrictVec S u₀ = -(restrictVec S u₀ - restrictVec S u) := by abel
        rw [hneg]
        unfold l2Norm
        rw [l2NormSq_neg]
      linarith
  have hε0 : 0 < ε := hric.1
  nlinarith [l2Norm_nonneg v₀]

-- Helper: v₀ ≠ 0 when residual r ≠ 0.
private lemma iter_v0_ne_zero {N d n : ℕ} {Φ : Matrix (Fin N) (Fin d) ℝ} {ε : ℝ}
    {v : Fin d → ℝ} {I : Finset (Fin d)} {r : Fin N → ℝ} {J J₀ : Finset (Fin d)}
    (hctx : ROMPIterContext n Φ ε v I r J J₀) :
    restrictVec (vecSupp v \ I) v ≠ 0 := by
  intro hv₀
  have hsupp : vecSupp v ⊆ I := by
    intro i hi
    by_contra hni
    have hval := congr_fun hv₀ i
    simp [restrictVec, Finset.mem_sdiff.mpr ⟨hi, hni⟩] at hval
    exact (Finset.mem_filter.mp hi).2 hval
  rcases hctx.2.2.2.2.2.1 with ⟨y, _, hmin, hr_eq⟩
  have hle := hmin v hsupp
  rw [sub_self, (l2Norm_eq_zero_iff 0).mpr rfl] at hle
  have hr0 : r = 0 := by
    rw [hr_eq]
    exact (l2Norm_eq_zero_iff _).mp (le_antisymm hle (l2Norm_nonneg _))
  exact hctx.2.2.2.2.2.2.1 hr0

-- Lemma 3.8 (Regularizing the energy): ‖u|_{J₀}‖₂ ≥ (0.32 / √(log₂ n)) ‖v₀‖₂.
private lemma regularize_energy_core {N d n : ℕ} {Φ : Matrix (Fin N) (Fin d) ℝ} {ε : ℝ}
    {v : Fin d → ℝ} {I : Finset (Fin d)} {r : Fin N → ℝ} {J J₀ : Finset (Fin d)}
    (hctx : ROMPIterContext n Φ ε v I r J J₀) :
    ((0.32 : ℝ) / Real.sqrt (Real.logb 2 (n : ℝ))) * l2Norm (restrictVec (vecSupp v \ I) v) ≤
      l2Norm (restrictVec J₀ (Φ.transpose.mulVec r)) := by
  have hn2 : 2 ≤ n := iter_n_ge_two hctx
  have hlog_ge : (1 : ℝ) ≤ Real.logb 2 (n : ℝ) := by
    calc (1 : ℝ) = Real.logb 2 2 := by rw [Real.logb_self_eq_one (by norm_num)]
      _ ≤ Real.logb 2 (n : ℝ) := Real.logb_le_logb_of_le (by norm_num) (by norm_num)
            (by exact_mod_cast hn2)
  have hsqrt_ge : (1 : ℝ) ≤ Real.sqrt (Real.logb 2 (n : ℝ)) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hlog_ge
  set v₀ : Fin d → ℝ := restrictVec (vecSupp v \ I) v
  set u : Fin d → ℝ := Φ.transpose.mulVec r
  have hJ := hctx.2.2.2.2.2.2.2.1
  have hJ₀ := hctx.2.2.2.2.2.2.2.2
  have huJ : (0.8 : ℝ) * l2Norm v₀ ≤ l2Norm (restrictVec J u) := localize_energy_core hctx
  have hv₀_pos : 0 < l2Norm v₀ := l2Norm_pos_of_ne_zero (iter_v0_ne_zero hctx)
  have hJ_card_le : J.card ≤ n := by rw [hJ.2.1]; exact Nat.min_le_left _ _
  have hJ_pos : 0 < J.card := by
    by_contra h0
    have hJe : J = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp (Nat.le_of_not_lt h0))
    rw [hJe] at huJ
    have : l2Norm (restrictVec ∅ u) = 0 := by simp [l2Norm, l2NormSq, restrictVec]
    linarith
  by_cases hJ1 : J.card = 1
  · have hJcomp : IsComparable u J := by
      rcases Finset.card_eq_one.mp hJ1 with ⟨a, rfl⟩
      intro i hi j hj
      simp only [Finset.mem_singleton] at hi hj
      rw [hi, hj]
      linarith [abs_nonneg (u a)]
    have hmax := hJ₀.2.2 J (Finset.Subset.refl J) hJcomp
    have hcoef : (0.32 : ℝ) / Real.sqrt (Real.logb 2 (n : ℝ)) ≤ (0.8 : ℝ) := by
      calc (0.32 : ℝ) / Real.sqrt (Real.logb 2 (n : ℝ)) ≤ (0.32 : ℝ) :=
            div_le_self (by norm_num) hsqrt_ge
        _ ≤ (0.8 : ℝ) := by norm_num
    nlinarith
  · have hJ_gt1 : 1 < J.card := by omega
    let e : Fin J.card ≃ J := (Fintype.equivFinOfCardEq (Fintype.card_coe J)).symm
    let y : Fin J.card → ℝ := fun k => u (e k).1
    rcases regularization_lemma hJ_gt1 y with ⟨A, hAcomp, hAbig⟩
    let K : Finset (Fin d) := A.image (fun k => (e k).1)
    have hKsub : K ⊆ J := by
      intro i hi
      rcases Finset.mem_image.mp hi with ⟨k, _, rfl⟩
      exact (e k).2
    have hKcomp : IsComparable u K := by
      intro i hi j hj
      rcases Finset.mem_image.mp hi with ⟨ki, hki, rfl⟩
      rcases Finset.mem_image.mp hj with ⟨kj, hkj, rfl⟩
      exact hAcomp ki hki kj hkj
    have hnorm_y : l2Norm y = l2Norm (restrictVec J u) := by
      unfold l2Norm
      congr 1
      rw [l2NormSq, l2NormSq_restrict]
      have h1 : ∑ k : Fin J.card, (y k) ^ 2 = ∑ x : J, (u x.1) ^ 2 :=
        Equiv.sum_comp e (fun x : J => (u x.1) ^ 2)
      rw [h1, Finset.sum_coe_sort J (fun i => (u i) ^ 2)]
    have hnorm_A : l2Norm (restrictVec A y) = l2Norm (restrictVec K u) := by
      unfold l2Norm
      congr 1
      rw [l2NormSq_restrict, l2NormSq_restrict]
      symm
      exact Finset.sum_image (fun a _ b _ hab => e.injective (Subtype.ext hab))
    have hlog_mono : Real.sqrt (Real.logb 2 (J.card : ℝ)) ≤ Real.sqrt (Real.logb 2 (n : ℝ)) := by
      refine Real.sqrt_le_sqrt ?_
      exact Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast (by omega : 0 < J.card))
        (by exact_mod_cast hJ_card_le)
    have hlogJ_pos : 0 < Real.sqrt (Real.logb 2 (J.card : ℝ)) := by
      refine Real.sqrt_pos.mpr ?_
      have h2 : (2 : ℝ) ≤ (J.card : ℝ) := by exact_mod_cast hJ_gt1
      calc (0 : ℝ) < 1 := by norm_num
        _ = Real.logb 2 2 := by rw [Real.logb_self_eq_one (by norm_num)]
        _ ≤ Real.logb 2 (J.card : ℝ) := Real.logb_le_logb_of_le (by norm_num) (by norm_num) h2
    have hfactor : (1 / ((2.5 : ℝ) * Real.sqrt (Real.logb 2 (n : ℝ)))) ≤
        (1 / ((2.5 : ℝ) * Real.sqrt (Real.logb 2 (J.card : ℝ)))) :=
      div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith)
    have hmax := hJ₀.2.2 K hKsub hKcomp
    rw [hnorm_y, hnorm_A] at hAbig
    have hcoef_eq : (1 / ((2.5 : ℝ) * Real.sqrt (Real.logb 2 (n : ℝ)))) * (0.8 : ℝ) =
        (0.32 : ℝ) / Real.sqrt (Real.logb 2 (n : ℝ)) := by ring
    calc ((0.32 : ℝ) / Real.sqrt (Real.logb 2 (n : ℝ))) * l2Norm v₀
        = (1 / ((2.5 : ℝ) * Real.sqrt (Real.logb 2 (n : ℝ)))) * ((0.8 : ℝ) * l2Norm v₀) := by
          rw [← hcoef_eq]; ring
      _ ≤ (1 / ((2.5 : ℝ) * Real.sqrt (Real.logb 2 (n : ℝ)))) * l2Norm (restrictVec J u) :=
          mul_le_mul_of_nonneg_left huJ
            (div_nonneg (by norm_num) (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)))
      _ ≤ (1 / ((2.5 : ℝ) * Real.sqrt (Real.logb 2 (J.card : ℝ)))) * l2Norm (restrictVec J u) :=
          mul_le_mul_of_nonneg_right hfactor (l2Norm_nonneg _)
      _ ≤ l2Norm (restrictVec K u) := hAbig
      _ ≤ l2Norm (restrictVec J₀ u) := hmax

-- Core step of Theorem 3.1 (Iteration Invariant given |supp(v) ∪ I| ≤ 2n)
private lemma iter_step_invariant {N d n : ℕ} {Φ : Matrix (Fin N) (Fin d) ℝ} {ε : ℝ}
    {v : Fin d → ℝ} {I : Finset (Fin d)} {r : Fin N → ℝ} {J J₀ : Finset (Fin d)}
    (hctx : ROMPIterContext n Φ ε v I r J J₀) :
    J₀.Nonempty ∧ Disjoint J₀ I ∧ (J₀.card : ℝ) ≤ 2 * ((J₀ ∩ vecSupp v).card : ℝ) := by
  have hε_eq := hctx.1
  have hric := hctx.2.1
  have hres := hctx.2.2.2.2.2.1
  have hJ := hctx.2.2.2.2.2.2.2.1
  have hJ₀ := hctx.2.2.2.2.2.2.2.2
  have hn2 : 2 ≤ n := iter_n_ge_two hctx
  have hε_le : ε ≤ (0.03 : ℝ) := iter_eps_le hctx
  have hlog_ge : (1 : ℝ) ≤ Real.logb 2 (n : ℝ) := by
    calc (1 : ℝ) = Real.logb 2 2 := by rw [Real.logb_self_eq_one (by norm_num)]
      _ ≤ Real.logb 2 (n : ℝ) := Real.logb_le_logb_of_le (by norm_num) (by norm_num)
            (by exact_mod_cast hn2)
  have hsqrt_pos : 0 < Real.sqrt (Real.logb 2 (n : ℝ)) := Real.sqrt_pos.mpr (by linarith)
  set v₀ : Fin d → ℝ := restrictVec (vecSupp v \ I) v
  set u₀ : Fin d → ℝ := Φ.transpose.mulVec (Φ.mulVec v₀)
  set u : Fin d → ℝ := Φ.transpose.mulVec r
  have hv₀_pos : 0 < l2Norm v₀ := l2Norm_pos_of_ne_zero (iter_v0_ne_zero hctx)
  have hreg_lb : ((0.32 : ℝ) / Real.sqrt (Real.logb 2 (n : ℝ))) * l2Norm v₀ ≤
      l2Norm (restrictVec J₀ u) := regularize_energy_core hctx
  -- 1. J₀ is nonempty.
  have hJ₀_ne : J₀.Nonempty := by
    by_contra hempty
    have he : J₀ = ∅ := Finset.not_nonempty_iff_eq_empty.mp hempty
    rw [he] at hreg_lb
    have hz : l2Norm (restrictVec ∅ u) = 0 := by simp [l2Norm, l2NormSq, restrictVec]
    have hpos : 0 < ((0.32 : ℝ) / Real.sqrt (Real.logb 2 (n : ℝ))) * l2Norm v₀ :=
      mul_pos (div_pos (by norm_num) hsqrt_pos) hv₀_pos
    linarith
  -- 2. J₀ is disjoint from I.
  have hJ₀_disj : Disjoint J₀ I := by
    rcases (isUpdateResidual_iff_orthProj Φ (Φ.mulVec v) I r).mp hres with ⟨p, hp, hr_eq⟩
    refine Finset.disjoint_left.mpr (fun i hiJ₀ hiI => ?_)
    have hiJ : i ∈ J := hJ₀.1 hiJ₀
    have hisupp : i ∈ vecSupp u := hJ.1 hiJ
    have hui_ne : u i ≠ 0 := (Finset.mem_filter.mp hisupp).2
    let e_i : Fin d → ℝ := Pi.single i 1
    have hei_supp : vecSupp e_i ⊆ I := by
      intro j hj
      simp only [vecSupp, Finset.mem_filter, Finset.mem_univ, true_and, e_i] at hj
      by_cases hji : j = i
      · exact hji ▸ hiI
      · simp [Pi.single_eq_of_ne hji] at hj
    have hzero : u i = 0 := by
      calc u i = l2Dot u e_i := by
            simp [l2Dot, e_i, Pi.single_apply]
        _ = l2Dot r (Φ.mulVec e_i) := l2Dot_mulVec_transpose Φ r e_i
        _ = 0 := by rw [hr_eq]; exact hp.2 (Φ.mulVec e_i) ⟨e_i, hei_supp, rfl⟩
    exact hui_ne hzero
  -- 3. |J₀ ∩ supp(v)| ≥ (1/2) |J₀|.
  have hhalf : (J₀.card : ℝ) ≤ 2 * ((J₀ ∩ vecSupp v).card : ℝ) := by
    by_contra hlt
    push_neg at hlt
    set Λ : Finset (Fin d) := J₀ \ vecSupp v
    have hsplit : J₀.card = Λ.card + (J₀ ∩ vecSupp v).card := by
      rw [← Finset.card_sdiff_add_card_inter J₀ (vecSupp v)]
    have hcard_lt : ((J₀ ∩ vecSupp v).card : ℝ) < (Λ.card : ℝ) := by
      have hcast : (J₀.card : ℝ) = (Λ.card : ℝ) + ((J₀ ∩ vecSupp v).card : ℝ) := by
        exact_mod_cast hsplit
      linarith
    have hΛ_ne : Λ.Nonempty := by
      refine Finset.card_pos.mp ?_
      have : (0 : ℝ) < (Λ.card : ℝ) := lt_of_le_of_lt (Nat.cast_nonneg _) hcard_lt
      exact_mod_cast this
    -- Lower bound ‖u|_Λ‖₂ > (1/√5) ‖u|_{J₀}‖₂ ≥ (1 / (7 √(log₂ n))) ‖v₀‖₂.
    rcases Finset.exists_min_image J₀ (fun i => |u i|) hJ₀_ne with ⟨jmin, hjmin, hmin⟩
    have hjmin_pos : 0 < |u jmin| :=
      abs_pos.mpr (Finset.mem_filter.mp (hJ.1 (hJ₀.1 hjmin))).2
    have hΛ_sq : (Λ.card : ℝ) * |u jmin| ^ 2 ≤ ∑ i ∈ Λ, (u i) ^ 2 := by
      calc (Λ.card : ℝ) * |u jmin| ^ 2 = ∑ _i ∈ Λ, |u jmin| ^ 2 := by simp
        _ ≤ ∑ i ∈ Λ, (u i) ^ 2 := by
          refine Finset.sum_le_sum (fun i hi => ?_)
          have := sq_le_sq' (by linarith [abs_nonneg (u jmin), abs_nonneg (u i)])
            (hmin i (Finset.mem_sdiff.mp hi).1)
          simpa [sq_abs] using this
    have hgood_sq : ∑ i ∈ J₀ ∩ vecSupp v, (u i) ^ 2 ≤
        4 * ((J₀ ∩ vecSupp v).card : ℝ) * |u jmin| ^ 2 := by
      calc ∑ i ∈ J₀ ∩ vecSupp v, (u i) ^ 2
          ≤ ∑ _i ∈ J₀ ∩ vecSupp v, (2 * |u jmin|) ^ 2 := by
            refine Finset.sum_le_sum (fun i hi => ?_)
            have hcomp : |u i| ≤ 2 * |u jmin| := hJ₀.2.1 i (Finset.mem_inter.mp hi).1 jmin hjmin
            have := sq_le_sq' (by linarith [abs_nonneg (u i), abs_nonneg (u jmin)]) hcomp
            simpa [sq_abs] using this
        _ = ((J₀ ∩ vecSupp v).card : ℝ) * (2 * |u jmin|) ^ 2 := by simp
        _ = 4 * ((J₀ ∩ vecSupp v).card : ℝ) * |u jmin| ^ 2 := by ring
    have hsum_J₀ : ∑ i ∈ J₀, (u i) ^ 2 =
        ∑ i ∈ Λ, (u i) ^ 2 + ∑ i ∈ J₀ ∩ vecSupp v, (u i) ^ 2 :=
      (Finset.sum_sdiff (Finset.inter_subset_left (s₁ := J₀) (s₂ := vecSupp v))).symm.trans (by
        congr 1; simp [Λ, Finset.sdiff_inter_self_left])
    have h5_lt : l2NormSq (restrictVec J₀ u) < 5 * l2NormSq (restrictVec Λ u) := by
      rw [l2NormSq_restrict, l2NormSq_restrict, hsum_J₀]
      have hsq_pos : 0 < |u jmin| ^ 2 := sq_pos_of_pos hjmin_pos
      nlinarith
    have hlb : (1 / (7 * Real.sqrt (Real.logb 2 (n : ℝ)))) * l2Norm v₀ <
        l2Norm (restrictVec Λ u) := by
      have hstep1 : ((1 / (7 * Real.sqrt (Real.logb 2 (n : ℝ)))) * l2Norm v₀) ^ 2 * 5 ≤
          (l2Norm (restrictVec J₀ u)) ^ 2 := by
        have hsq := sq_le_sq' (by
          linarith [l2Norm_nonneg (restrictVec J₀ u),
            mul_nonneg (div_nonneg (by norm_num : (0 : ℝ) ≤ 0.32) hsqrt_pos.le) hv₀_pos.le])
          hreg_lb
        refine le_trans ?_ hsq
        rw [mul_pow, mul_pow, div_pow, div_pow, mul_pow, Real.sq_sqrt (by linarith)]
        have hlog_pos : 0 < Real.logb 2 (n : ℝ) := by linarith
        have hconst : (1 / (7 ^ 2 * Real.logb 2 (n : ℝ))) * 5 ≤
            ((0.32 : ℝ) ^ 2 / Real.logb 2 (n : ℝ)) := by
          field_simp; norm_num
        nlinarith [sq_nonneg (l2Norm v₀)]
      rw [l2Norm_sq] at hstep1
      have hsq_lt : ((1 / (7 * Real.sqrt (Real.logb 2 (n : ℝ)))) * l2Norm v₀) ^ 2 <
          (l2Norm (restrictVec Λ u)) ^ 2 := by
        rw [l2Norm_sq]; linarith
      have ha_nn : 0 ≤ (1 / (7 * Real.sqrt (Real.logb 2 (n : ℝ)))) * l2Norm v₀ :=
        mul_nonneg (div_nonneg (by norm_num) (mul_nonneg (by norm_num) hsqrt_pos.le)) hv₀_pos.le
      nlinarith [l2Norm_nonneg (restrictVec Λ u), ha_nn]
    -- Upper bound ‖u|_Λ‖₂ ≤ 4.43 ε ‖v₀‖₂.
    have hΛ_card_n : Λ.card ≤ n := by
      calc Λ.card ≤ J₀.card := Finset.card_le_card Finset.sdiff_subset
        _ ≤ J.card := Finset.card_le_card hJ₀.1
        _ ≤ n := by rw [hJ.2.1]; exact Nat.min_le_left _ _
    have hΛ_card_2n : Λ.card ≤ 2 * n := by omega
    have hdiff_u : l2Norm (restrictVec Λ u - restrictVec Λ u₀) ≤ (2.4 : ℝ) * ε * l2Norm v₀ := by
      have h1 := approx_observation_core hctx hΛ_card_2n
      have heq : restrictVec Λ u - restrictVec Λ u₀ = -(restrictVec Λ (u₀ - u)) := by
        rw [restrictVec_sub]; abel
      rw [heq]
      unfold l2Norm
      rw [l2NormSq_neg]
      exact h1
    have hv₀_Λ : restrictVec Λ v₀ = 0 := by
      funext i
      simp only [restrictVec, v₀, Λ, Finset.mem_sdiff, Pi.zero_apply]
      split_ifs with h1 h2
      · exact (h1.2 h2.1).elim
      · rfl
      · rfl
    have hv₀_sp : IsSparse n v₀ := by
      calc (vecSupp v₀).card ≤ (vecSupp v \ I).card :=
            Finset.card_le_card (vecSupp_restrict_subset _ v)
        _ ≤ (vecSupp v).card := Finset.card_le_card Finset.sdiff_subset
        _ ≤ n := hctx.2.2.2.1
    have hu₀_Λ : l2Norm (restrictVec Λ u₀) ≤ (2.03 : ℝ) * ε * l2Norm v₀ := by
      have hloc := ric_local_approx_of_le hric hε_le hv₀_sp hΛ_card_n
      rw [hv₀_Λ, sub_zero] at hloc
      exact hloc
    have hub : l2Norm (restrictVec Λ u) ≤ (4.43 : ℝ) * ε * l2Norm v₀ := by
      have htri := l2Norm_add_le (restrictVec Λ u - restrictVec Λ u₀) (restrictVec Λ u₀)
      have heq : (restrictVec Λ u - restrictVec Λ u₀) + restrictVec Λ u₀ = restrictVec Λ u := by abel
      rw [heq] at htri
      linarith
    have hcontra : (4.43 : ℝ) * ε < 1 / (7 * Real.sqrt (Real.logb 2 (n : ℝ))) := by
      rw [hε_eq]
      have h1 : (4.43 : ℝ) * ((0.03 : ℝ) / Real.sqrt (Real.logb 2 (n : ℝ))) =
          ((4.43 : ℝ) * (0.03 : ℝ)) / Real.sqrt (Real.logb 2 (n : ℝ)) := by ring
      have h2 : 1 / (7 * Real.sqrt (Real.logb 2 (n : ℝ))) =
          (1 / 7 : ℝ) / Real.sqrt (Real.logb 2 (n : ℝ)) := by ring
      rw [h1, h2]
      exact div_lt_div_of_pos_right (by norm_num) hsqrt_pos
    nlinarith
  exact ⟨hJ₀_ne, hJ₀_disj, hhalf⟩

-- Induction along any valid ROMP trace: accumulates invariant and |supp(v) ∪ I k| ≤ 2n.
private lemma trace_invariant {N d n : ℕ} {Φ : Matrix (Fin N) (Fin d) ℝ} {ε : ℝ}
    {v : Fin d → ℝ} {t : ℕ} {I : ℕ → Finset (Fin d)} {r : ℕ → Fin N → ℝ}
    (hε : ε = (0.03 : ℝ) / Real.sqrt (Real.logb 2 (n : ℝ)))
    (hric : IsRIC Φ (2 * n) ε)
    (hv_ne : v ≠ 0) (hv_sp : IsSparse n v)
    (htrace : ValidROMPTrace Φ n (Φ.mulVec v) t I r) :
    ((I t).card : ℝ) ≤ 2 * ((I t ∩ vecSupp v).card : ℝ) ∧
    t ≤ (I t ∩ vecSupp v).card ∧
    (vecSupp v ∪ I t).card ≤ 2 * n := by
  induction t with
  | zero =>
    rw [htrace.1]
    simp only [Finset.card_empty, Nat.cast_zero, Finset.empty_inter, mul_zero,
      le_refl, true_and, Finset.union_empty]
    exact le_trans hv_sp (by omega)
  | succ k ih =>
    have htr_k : ValidROMPTrace Φ n (Φ.mulVec v) k I r :=
      ⟨htrace.1, htrace.2.1, fun j hj => htrace.2.2 j (Nat.lt_succ_of_lt hj)⟩
    rcases ih htr_k with ⟨hIhalf, hIstep, hIunion⟩
    have hres_k : IsUpdateResidual Φ (Φ.mulVec v) (I k) (r k) := by
      cases k with
      | zero =>
        rw [htrace.1, htrace.2.1]
        refine ⟨0, by simp [vecSupp], ?_, by simp [Matrix.mulVec_zero]⟩
        intro z hz
        have hz0 : z = 0 := by
          funext i; by_contra hzi
          have : i ∈ vecSupp z := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hzi⟩
          exact Finset.notMem_empty i (hz this)
        simp [hz0, Matrix.mulVec_zero]
      | succ j =>
        rcases htrace.2.2 j (Nat.lt_succ_of_lt (Nat.lt_succ_self j)) with ⟨_, _, hstep⟩
        exact hstep.2.2.2.2
    rcases htrace.2.2 k (Nat.lt_succ_self k) with ⟨J, J₀, hrk_ne, hJ, hJ₀, hIsucc, _⟩
    have hctx : ROMPIterContext n Φ ε v (I k) (r k) J J₀ :=
      ⟨hε, hric, hv_ne, hv_sp, hIunion, hres_k, hrk_ne, hJ, hJ₀⟩
    rcases iter_step_invariant hctx with ⟨hJ₀_ne, hJ₀_disj, hJ₀_half⟩
    have hcard_I : (I (k + 1)).card = (I k).card + J₀.card := by
      rw [hIsucc, Finset.card_union_of_disjoint hJ₀_disj.symm]
    have hdisj_inter : Disjoint (I k ∩ vecSupp v) (J₀ ∩ vecSupp v) :=
      hJ₀_disj.symm.mono Finset.inter_subset_left Finset.inter_subset_left
    have hcard_inter : (I (k + 1) ∩ vecSupp v).card =
        (I k ∩ vecSupp v).card + (J₀ ∩ vecSupp v).card := by
      rw [hIsucc, Finset.union_inter_distrib_right, Finset.card_union_of_disjoint hdisj_inter]
    have hJ₀_inter_pos : 1 ≤ (J₀ ∩ vecSupp v).card := by
      have hpos : (0 : ℝ) < (J₀.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hJ₀_ne
      have : (0 : ℝ) < ((J₀ ∩ vecSupp v).card : ℝ) := by linarith
      exact_mod_cast this
    have hnew_half : ((I (k + 1)).card : ℝ) ≤ 2 * ((I (k + 1) ∩ vecSupp v).card : ℝ) := by
      have c1 : ((I (k + 1)).card : ℝ) = ((I k).card : ℝ) + (J₀.card : ℝ) := by
        exact_mod_cast hcard_I
      have c2 : ((I (k + 1) ∩ vecSupp v).card : ℝ) =
          ((I k ∩ vecSupp v).card : ℝ) + ((J₀ ∩ vecSupp v).card : ℝ) := by
        exact_mod_cast hcard_inter
      linarith
    have hnew_step : k + 1 ≤ (I (k + 1) ∩ vecSupp v).card := by omega
    have hnew_union : (vecSupp v ∪ I (k + 1)).card ≤ 2 * n := by
      have hsub : vecSupp v ∪ I (k + 1) = vecSupp v ∪ (I (k + 1) \ vecSupp v) := by
        ext i; simp only [Finset.mem_union, Finset.mem_sdiff]; tauto
      have hsplit : (I (k + 1)).card =
          (I (k + 1) \ vecSupp v).card + (I (k + 1) ∩ vecSupp v).card :=
        (Finset.card_sdiff_add_card_inter (I (k + 1)) (vecSupp v)).symm
      have hfalse_le : (I (k + 1) \ vecSupp v).card ≤ (I (k + 1) ∩ vecSupp v).card := by
        have hs : ((I (k + 1)).card : ℝ) =
            ((I (k + 1) \ vecSupp v).card : ℝ) + ((I (k + 1) ∩ vecSupp v).card : ℝ) := by
          exact_mod_cast hsplit
        have : ((I (k + 1) \ vecSupp v).card : ℝ) ≤ ((I (k + 1) ∩ vecSupp v).card : ℝ) := by
          linarith
        exact_mod_cast this
      calc (vecSupp v ∪ I (k + 1)).card
          = (vecSupp v ∪ (I (k + 1) \ vecSupp v)).card := by rw [hsub]
        _ ≤ (vecSupp v).card + (I (k + 1) \ vecSupp v).card := Finset.card_union_le _ _
        _ ≤ (vecSupp v).card + (I (k + 1) ∩ vecSupp v).card := Nat.add_le_add_left hfalse_le _
        _ ≤ (vecSupp v).card + (vecSupp v).card :=
            Nat.add_le_add_left (Finset.card_le_card Finset.inter_subset_right) _
        _ ≤ n + n := Nat.add_le_add hv_sp hv_sp
        _ = 2 * n := by omega
    exact ⟨hnew_half, hnew_step, hnew_union⟩

-- Formalized numbered claims and proofs/refutations

/-- Theorem 1.1 (Sparse recovery under RIC [CT decoding]): exact recovery via L1-minimization. -/
def claim_1 : Prop :=
  ∀ (N d n : ℕ) (Φ : Matrix (Fin N) (Fin d) ℝ),
    IsRIC Φ (3 * n) (0.2 : ℝ) →
    ∀ x : Fin d → ℝ, IsSparse n x →
      (∀ u : Fin d → ℝ, Φ.mulVec u = Φ.mulVec x → l1Norm x ≤ l1Norm u) ∧
      (∀ u : Fin d → ℝ, Φ.mulVec u = Φ.mulVec x → l1Norm u = l1Norm x → u = x)

theorem prove_claim_1 : claim_1 := by
  intro N d n Φ hric x hx
  exact cando_tao_l1_recovery hric hx

/-- Theorem 1.2 (Exact sparse recovery via ROMP): terminates in at most n steps with supp(v) ⊆ I and |I| ≤ 2n. -/
def claim_2 : Prop :=
  ∀ (N d n : ℕ) (Φ : Matrix (Fin N) (Fin d) ℝ) (ε : ℝ),
    ε = (0.03 : ℝ) / Real.sqrt (Real.logb 2 (n : ℝ)) →
    IsRIC Φ (2 * n) ε →
    ∀ v : Fin d → ℝ, IsSparse n v →
      ∀ (t : ℕ) (I : ℕ → Finset (Fin d)) (r : ℕ → Fin N → ℝ),
        ValidROMPTrace Φ n (Φ.mulVec v) t I r →
        t ≤ n ∧
        (r t = 0 → vecSupp v ⊆ I t ∧ (I t).card ≤ 2 * n) ∧
        (r t ≠ 0 → t < n ∧ ∃ J J₀ I' r', ROMPStep Φ n (Φ.mulVec v) (I t) (r t) J J₀ I' r')

theorem prove_claim_2 : claim_2 := by
  intro N d n Φ ε hε hric v hv_sp t I r htrace
  by_cases hv0 : v = 0
  · subst hv0
    have hrt0 : r t = 0 := by
      cases t with
      | zero => rw [htrace.2.1, Matrix.mulVec_zero]
      | succ k =>
        rcases htrace.2.2 k (Nat.lt_succ_self k) with ⟨_, _, _, _, hstep⟩
        have htr_k : ValidROMPTrace Φ n (Φ.mulVec 0) k I r :=
          ⟨htrace.1, htrace.2.1, fun j hj => htrace.2.2 j (Nat.lt_succ_of_lt hj)⟩
        exfalso
        clear hstep
        induction k with
        | zero => exact htrace.2.2 0 (Nat.zero_lt_succ _) |>.choose_spec.choose_spec.1
                    (by rw [htr_k.2.1, Matrix.mulVec_zero])
        | succ j _ =>
          rcases htrace.2.2 0 (Nat.zero_lt_succ _) with ⟨_, _, h0⟩
          exact h0.1 (by rw [htrace.2.1, Matrix.mulVec_zero])
    have hI0 : t = 0 := by
      cases t with
      | zero => rfl
      | succ k =>
        rcases htrace.2.2 0 (Nat.zero_lt_succ k) with ⟨_, _, h0⟩
        exact absurd (by rw [htrace.2.1, Matrix.mulVec_zero]) h0.1
    subst hI0
    refine ⟨Nat.zero_le n, ?_, fun hne => absurd hrt0 hne⟩
    intro _
    rw [htrace.1]
    simp [vecSupp]
  · rcases trace_invariant hε hric hv0 hv_sp htrace with ⟨hIhalf, hIstep, hIunion⟩
    have hIt_le_n : (I t ∩ vecSupp v).card ≤ n :=
      le_trans (Finset.card_le_card Finset.inter_subset_right) hv_sp
    have ht_le_n : t ≤ n := le_trans hIstep hIt_le_n
    refine ⟨ht_le_n, ?_, ?_⟩
    · intro hrt0
      have hres_t : IsUpdateResidual Φ (Φ.mulVec v) (I t) (r t) := by
        cases t with
        | zero =>
          rw [htrace.1, htrace.2.1]
          refine ⟨0, by simp [vecSupp], ?_, by simp [Matrix.mulVec_zero]⟩
          intro z hz
          have hz0 : z = 0 := by
            funext i; by_contra hzi
            exact Finset.notMem_empty i (hz (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hzi⟩))
          simp [hz0, Matrix.mulVec_zero]
        | succ k =>
          rcases htrace.2.2 k (Nat.lt_succ_self k) with ⟨_, _, hstep⟩
          exact hstep.2.2.2.2
      rcases hres_t with ⟨y, hy_supp, _, hr_eq⟩
      rw [hrt0] at hr_eq
      have hΦeq : Φ.mulVec (v - y) = 0 := by
        rw [Matrix.mulVec_sub]; exact hr_eq.symm
      have hsp_vy : IsSparse (2 * n) (v - y) := by
        refine le_trans (Finset.card_le_card ?_) hIunion
        intro i hi
        rcases Finset.mem_union.mp (vecSupp_sub_subset v y hi) with h1 | h2
        · exact Finset.mem_union_left _ h1
        · exact Finset.mem_union_right _ (hy_supp h2)
      have hlo := (hric.2.2 (v - y) hsp_vy).1
      rw [hΦeq, (l2Norm_eq_zero_iff 0).mpr rfl] at hlo
      have hvy0 : l2Norm (v - y) = 0 := by
        have h1m : 0 < 1 - ε := by linarith [hric.2.1]
        have hnn : 0 ≤ l2Norm (v - y) := l2Norm_nonneg (v - y)
        nlinarith
      have hvy : v = y := sub_eq_zero.mp ((l2Norm_eq_zero_iff _).mp hvy0)
      have hsupp_sub : vecSupp v ⊆ I t := hvy ▸ hy_supp
      have hcard_I : (I t).card ≤ 2 * n := by
        have : ((I t).card : ℝ) ≤ 2 * (n : ℝ) := by
          have hc : ((I t ∩ vecSupp v).card : ℝ) ≤ (n : ℝ) := by exact_mod_cast hIt_le_n
          linarith
        exact_mod_cast this
      exact ⟨hsupp_sub, hcard_I⟩
    · intro hrt_ne
      have hres_t : IsUpdateResidual Φ (Φ.mulVec v) (I t) (r t) := by
        cases t with
        | zero =>
          rw [htrace.1, htrace.2.1]
          refine ⟨0, by simp [vecSupp], ?_, by simp [Matrix.mulVec_zero]⟩
          intro z hz
          have hz0 : z = 0 := by
            funext i; by_contra hzi
            exact Finset.notMem_empty i (hz (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hzi⟩))
          simp [hz0, Matrix.mulVec_zero]
        | succ k =>
          rcases htrace.2.2 k (Nat.lt_succ_self k) with ⟨_, _, hstep⟩
          exact hstep.2.2.2.2
      rcases exists_identifySet n (Φ.transpose.mulVec (r t)) with ⟨J, hJ⟩
      rcases exists_regularizeSet (Φ.transpose.mulVec (r t)) J with ⟨J₀, hJ₀⟩
      rcases exists_updateResidual Φ (Φ.mulVec v) (I t ∪ J₀) with ⟨r', hr'⟩
      have hctx : ROMPIterContext n Φ ε v (I t) (r t) J J₀ :=
        ⟨hε, hric, hv0, hv_sp, hIunion, hres_t, hrt_ne, hJ, hJ₀⟩
      rcases iter_step_invariant hctx with ⟨hJ₀_ne, hJ₀_disj, hJ₀_half⟩
      have hJ₀_inter_pos : 1 ≤ (J₀ ∩ vecSupp v).card := by
        have hpos : (0 : ℝ) < (J₀.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hJ₀_ne
        have : (0 : ℝ) < ((J₀ ∩ vecSupp v).card : ℝ) := by linarith
        exact_mod_cast this
      have hdisj_inter : Disjoint (I t ∩ vecSupp v) (J₀ ∩ vecSupp v) :=
        hJ₀_disj.symm.mono Finset.inter_subset_left Finset.inter_subset_left
      have hcard_u : (I t ∩ vecSupp v).card + (J₀ ∩ vecSupp v).card ≤ (vecSupp v).card := by
        rw [← Finset.card_union_of_disjoint hdisj_inter]
        exact Finset.card_le_card (Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right)
      have hv_card : (vecSupp v).card ≤ n := hv_sp
      have ht_lt : t < n := by omega
      exact ⟨ht_lt, J, J₀, I t ∪ J₀, r', hrt_ne, hJ, hJ₀, rfl, hr'⟩

/-- Theorem 3.1 (Iteration Invariant of ROMP): at every iteration, J₀ ≠ ∅, J₀ ∩ I = ∅, and |J₀ ∩ supp(v)| ≥ (1/2)|J₀|. -/
def claim_3 : Prop :=
  ∀ (N d n : ℕ) (Φ : Matrix (Fin N) (Fin d) ℝ) (ε : ℝ),
    ε = (0.03 : ℝ) / Real.sqrt (Real.logb 2 (n : ℝ)) →
    IsRIC Φ (2 * n) ε →
    ∀ v : Fin d → ℝ, v ≠ 0 → IsSparse n v →
      ∀ (t : ℕ) (I : ℕ → Finset (Fin d)) (r : ℕ → Fin N → ℝ),
        ValidROMPTrace Φ n (Φ.mulVec v) t I r →
        ∀ (J J₀ : Finset (Fin d)) (I' : Finset (Fin d)) (r' : Fin N → ℝ),
          ROMPStep Φ n (Φ.mulVec v) (I t) (r t) J J₀ I' r' →
          J₀.Nonempty ∧ Disjoint J₀ (I t) ∧ (J₀.card : ℝ) ≤ 2 * ((J₀ ∩ vecSupp v).card : ℝ)

theorem prove_claim_3 : claim_3 := by
  intro N d n Φ ε hε hric v hv_ne hv_sp t I r htrace J J₀ I' r' hstep
  have hIunion := (trace_invariant hε hric hv_ne hv_sp htrace).2.2
  have hres_t : IsUpdateResidual Φ (Φ.mulVec v) (I t) (r t) := by
    cases t with
    | zero =>
      rw [htrace.1, htrace.2.1]
      refine ⟨0, by simp [vecSupp], ?_, by simp [Matrix.mulVec_zero]⟩
      intro z hz
      have hz0 : z = 0 := by
        funext i; by_contra hzi
        exact Finset.notMem_empty i (hz (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hzi⟩))
      simp [hz0, Matrix.mulVec_zero]
    | succ k =>
      rcases htrace.2.2 k (Nat.lt_succ_self k) with ⟨_, _, hst⟩
      exact hst.2.2.2.2
  have hctx : ROMPIterContext n Φ ε v (I t) (r t) J J₀ :=
    ⟨hε, hric, hv_ne, hv_sp, hIunion, hres_t, hstep.1, hstep.2.1, hstep.2.2.1⟩
  exact iter_step_invariant hctx

/-- Proposition 3.2 (1) (Local approximation, as printed without ε ≤ 0.03): FALSE for ε = 1/2. -/
def claim_4 : Prop :=
  ∀ (N d n : ℕ) (Φ : Matrix (Fin N) (Fin d) ℝ) (ε : ℝ),
    IsRIC Φ (2 * n) ε →
    ∀ (v : Fin d → ℝ), IsSparse n v →
      ∀ (I : Finset (Fin d)), I.card ≤ n →
        l2Norm (restrictVec I (Φ.transpose.mulVec (Φ.mulVec v)) - restrictVec I v) ≤
          (2.03 : ℝ) * ε * l2Norm v

theorem refute_claim_4 : ¬ claim_4 := by
  intro h
  let Φ : Matrix (Fin 2) (Fin 2) ℝ := (3 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
  have hric : IsRIC Φ (2 * 2) (1 / 2 : ℝ) := by
    refine ⟨by norm_num, by norm_num, ?_⟩
    intro w _
    have hmul : Φ.mulVec w = (3 / 2 : ℝ) • w := by
      simp [Φ, Matrix.smul_mulVec]
    rw [hmul, l2Norm_smul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]
    constructor <;> linarith [l2Norm_nonneg w]
  let v : Fin 2 → ℝ := fun i => if i = 0 then 1 else 0
  have hv_sp : IsSparse 2 v := by
    calc (vecSupp v).card ≤ (Finset.univ : Finset (Fin 2)).card :=
          Finset.card_le_card (Finset.subset_univ _)
      _ = 2 := by simp
  let I : Finset (Fin 2) := Finset.univ
  have hI : I.card ≤ 2 := by simp [I]
  have hineq := h 2 2 2 Φ (1 / 2 : ℝ) hric v hv_sp I hI
  have hmulv : Φ.mulVec v = (3 / 2 : ℝ) • v := by simp [Φ, Matrix.smul_mulVec]
  have htr : Φ.transpose = Φ := by simp [Φ, Matrix.transpose_smul]
  have hmul2 : Φ.transpose.mulVec (Φ.mulVec v) = (9 / 4 : ℝ) • v := by
    rw [htr, hmulv, Matrix.mulVec_smul, hmulv, smul_smul]; norm_num
  have hnorm_v : l2Norm v = 1 := by
    simp [l2Norm, l2NormSq, v, Fin.sum_univ_two]
  have hnorm_lhs : l2Norm (restrictVec I (Φ.transpose.mulVec (Φ.mulVec v)) - restrictVec I v) =
      (5 / 4 : ℝ) := by
    rw [hmul2]
    have hsub : restrictVec I ((9 / 4 : ℝ) • v) - restrictVec I v = (5 / 4 : ℝ) • v := by
      funext i
      simp only [restrictVec, I, Finset.mem_univ, if_true, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [hsub, l2Norm_smul, hnorm_v]
    norm_num
  rw [hnorm_lhs, hnorm_v] at hineq
  norm_num at hineq

/-- Proposition 3.2 (2) (Spectral norm): ‖(Φᵀ z)|_I‖₂ ≤ (1 + ε) ‖z‖₂ for |I| ≤ 2n. -/
def claim_5 : Prop :=
  ∀ (N d n : ℕ) (Φ : Matrix (Fin N) (Fin d) ℝ) (ε : ℝ),
    IsRIC Φ (2 * n) ε →
    ∀ (z : Fin N → ℝ) (I : Finset (Fin d)), I.card ≤ 2 * n →
      l2Norm (restrictVec I (Φ.transpose.mulVec z)) ≤ (1 + ε) * l2Norm z

theorem prove_claim_5 : claim_5 := by
  intro N d n Φ ε hric z I hI
  exact ric_spectral_norm hric z hI

/-- Proposition 3.2 (3) (Almost orthogonality of columns): ‖P_I P_J‖_{2→2} ≤ 2.2 ε. -/
def claim_6 : Prop :=
  ∀ (N d n : ℕ) (Φ : Matrix (Fin N) (Fin d) ℝ) (ε : ℝ),
    IsRIC Φ (2 * n) ε →
    ∀ (I J : Finset (Fin d)), Disjoint I J → (I ∪ J).card ≤ 2 * n →
      ∀ (z pJ pI : Fin N → ℝ),
        IsOrthProj (colRange Φ J) z pJ →
        IsOrthProj (colRange Φ I) pJ pI →
        l2Norm pI ≤ (2.2 : ℝ) * ε * l2Norm z

theorem prove_claim_6 : claim_6 := by
  intro N d n Φ ε hric I J hdisj hcard z pJ pI hpJ hpI
  exact ric_proj_op_bound hric hdisj hcard hpJ hpI

/-- Lemma 3.3 (Residual): r = P_E x where E = F^⊥ ∩ H. -/
def claim_7 : Prop :=
  ∀ (N d n : ℕ) (Φ : Matrix (Fin N) (Fin d) ℝ) (ε : ℝ)
    (v : Fin d → ℝ) (I : Finset (Fin d)) (r : Fin N → ℝ) (J J₀ : Finset (Fin d)),
    ROMPIterContext n Φ ε v I r J J₀ →
    IsOrthProj (l2Orth (colRange Φ I) ⊓ colRange Φ (vecSupp v ∪ I)) (Φ.mulVec v) r

theorem prove_claim_7 : claim_7 := by
  intro N d n Φ ε v I r J J₀ hctx
  exact residual_eq_proj_E Φ v I r hctx.2.2.2.2.2.1

/-- Lemma 3.4 (Approximation of the residual): ‖x₀ - r‖₂ ≤ 2.2 ε ‖x₀‖₂. -/
def claim_8 : Prop :=
  ∀ (N d n : ℕ) (Φ : Matrix (Fin N) (Fin d) ℝ) (ε : ℝ)
    (v : Fin d → ℝ) (I : Finset (Fin d)) (r : Fin N → ℝ) (J J₀ : Finset (Fin d)),
    ROMPIterContext n Φ ε v I r J J₀ →
    l2Norm (Φ.mulVec (restrictVec (vecSupp v \ I) v) - r) ≤
      (2.2 : ℝ) * ε * l2Norm (Φ.mulVec (restrictVec (vecSupp v \ I) v))

theorem prove_claim_8 : claim_8 := by
  intro N d n Φ ε v I r J J₀ hctx
  exact approx_residual_core hctx

/-- Lemma 3.5 (Approximation of the observation): ‖(u₀ - u)|_T‖₂ ≤ 2.4 ε ‖v₀‖₂ for |T| ≤ 2n. -/
def claim_9 : Prop :=
  ∀ (N d n : ℕ) (Φ : Matrix (Fin N) (Fin d) ℝ) (ε : ℝ)
    (v : Fin d → ℝ) (I : Finset (Fin d)) (r : Fin N → ℝ) (J J₀ : Finset (Fin d)),
    ROMPIterContext n Φ ε v I r J J₀ →
    ∀ T : Finset (Fin d), T.card ≤ 2 * n →
      l2Norm (restrictVec T
        (Φ.transpose.mulVec (Φ.mulVec (restrictVec (vecSupp v \ I) v)) - Φ.transpose.mulVec r)) ≤
        (2.4 : ℝ) * ε * l2Norm (restrictVec (vecSupp v \ I) v)

theorem prove_claim_9 : claim_9 := by
  intro N d n Φ ε v I r J J₀ hctx T hT
  exact approx_observation_core hctx hT

/-- Lemma 3.6 (Localizing the energy): ‖u|_J‖₂ ≥ 0.8 ‖v₀‖₂. -/
def claim_10 : Prop :=
  ∀ (N d n : ℕ) (Φ : Matrix (Fin N) (Fin d) ℝ) (ε : ℝ)
    (v : Fin d → ℝ) (I : Finset (Fin d)) (r : Fin N → ℝ) (J J₀ : Finset (Fin d)),
    ROMPIterContext n Φ ε v I r J J₀ →
    (0.8 : ℝ) * l2Norm (restrictVec (vecSupp v \ I) v) ≤
      l2Norm (restrictVec J (Φ.transpose.mulVec r))

theorem prove_claim_10 : claim_10 := by
  intro N d n Φ ε v I r J J₀ hctx
  exact localize_energy_core hctx

/-- Lemma 3.7 (Regularization): for any y ∈ ℝ^m with m > 1, exists comparable A with ‖y|_A‖₂ ≥ (1 / (2.5 √(log₂ m))) ‖y‖₂. -/
def claim_11 : Prop :=
  ∀ (m : ℕ), 1 < m → ∀ (y : Fin m → ℝ),
    ∃ A : Finset (Fin m),
      IsComparable y A ∧
      (1 / ((2.5 : ℝ) * Real.sqrt (Real.logb 2 (m : ℝ)))) * l2Norm y ≤
        l2Norm (restrictVec A y)

theorem prove_claim_11 : claim_11 := by
  intro m hm y
  exact regularization_lemma hm y

/-- Lemma 3.8 (Regularizing the energy): ‖u|_{J₀}‖₂ ≥ (0.32 / √(log₂ n)) ‖v₀‖₂. -/
def claim_12 : Prop :=
  ∀ (N d n : ℕ) (Φ : Matrix (Fin N) (Fin d) ℝ) (ε : ℝ)
    (v : Fin d → ℝ) (I : Finset (Fin d)) (r : Fin N → ℝ) (J J₀ : Finset (Fin d)),
    ROMPIterContext n Φ ε v I r J J₀ →
    ((0.32 : ℝ) / Real.sqrt (Real.logb 2 (n : ℝ))) * l2Norm (restrictVec (vecSupp v \ I) v) ≤
      l2Norm (restrictVec J₀ (Φ.transpose.mulVec r))

theorem prove_claim_12 : claim_12 := by
  intro N d n Φ ε v I r J J₀ hctx
  exact regularize_energy_core hctx

end Audit.A8330
