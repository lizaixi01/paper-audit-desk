import Mathlib
import Audit.A2568

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8311

open Audit.A2568

open Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
variable {n m r : ℕ} {T U : Mat n} {b : ℝ}

-- The frozen opBound uses coordinate sums. Identify it with the
-- Hilbert-space operator norm before applying matrix order arguments.
theorem actingNorm (T : Mat n) (x : EuclideanSpace ℂ (Fin n)) :
    ‖toEuclideanCLM (n:=Fin n) (𝕜:=ℂ) T x‖ = Real.sqrt (∑ i, Complex.normSq ((T.mulVec x.ofLp) i)) := by
  rw [EuclideanSpace.norm_eq]
  simp only [Complex.normSq_eq_norm_sq]
  rfl

theorem opEquivalence (T : Mat n) (hb : 0 ≤ b) : opBound T b ↔ ‖T‖ ≤ b := by
  rw [Matrix.cstar_norm_def]
  constructor
  · intro ho
    apply ContinuousLinearMap.opNorm_le_of_unit_norm hb
    intro x hx
    rw [actingNorm]
    apply ho
    simp only [Complex.normSq_eq_norm_sq,← EuclideanSpace.norm_sq_eq,hx,one_pow]
  intro ht x hx
  let y : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 x
  have hy : ‖y‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    change Real.sqrt (∑ i, ‖x i‖^2) = 1
    simp only [← Complex.normSq_eq_norm_sq,hx,Real.sqrt_one]
  have he := (toEuclideanCLM (n:=Fin n) (𝕜:=ℂ) T).le_opNorm y
  rw [actingNorm,hy,mul_one] at he
  exact he.trans ht

theorem projectionNorm (h : T.IsHermitian) (he : T*T=T) : ‖T‖ ≤ 1 := by
  have hv := Matrix.l2_opNorm_conjTranspose_mul_self T
  rw [h.eq,he] at hv
  nlinarith

theorem upperScalar (h : T.IsHermitian) (hn : ‖T‖ ≤ b) : T ≤ b • (1 : Mat n) := by
  have hh := IsSelfAdjoint.le_algebraMap_norm_self _ h.isSelfAdjoint
  rw [Algebra.algebraMap_eq_smul_one] at hh
  exact hh.trans (smul_le_smul_of_nonneg_right hn zero_le_one)

theorem normFromBounds (h : T.IsHermitian) (hb : 0 ≤ b)
    (hu : T ≤ b • (1 : Mat n)) (hl : -T ≤ b • (1 : Mat n)) : ‖T‖ ≤ b := by
  cases subsingleton_or_nontrivial (Mat n) with
  | inl hs => simpa only [Subsingleton.elim T 0,norm_zero] using hb
  | inr ht =>
    rw [← Algebra.algebraMap_eq_smul_one] at hu hl
    rcases CStarAlgebra.norm_or_neg_norm_mem_spectrum T h.isSelfAdjoint with he|he
    · exact (le_algebraMap_iff_spectrum_le h.isSelfAdjoint).mp hu _ he
    have hh : algebraMap ℝ (Mat n) (-b) ≤ T := by rw [map_neg];exact neg_le.mp hl
    exact neg_le_neg_iff.mp ((algebraMap_le_iff_le_spectrum h.isSelfAdjoint).mp hh _ he)

def doubleIndex (n : ℕ) : Fin n ⊕ Fin n ≃ Fin (2*n) :=
  finSumFinEquiv.trans (finCongr (two_mul n).symm)

def leftIndex (n : ℕ) (i : Fin n) := doubleIndex n (.inl i)
def rightIndex (n : ℕ) (i : Fin n) := doubleIndex n (.inr i)

theorem leftInjective (n : ℕ) : Function.Injective (leftIndex n) :=
  (doubleIndex n).injective.comp Sum.inl_injective
theorem rightInjective (n : ℕ) : Function.Injective (rightIndex n) :=
  (doubleIndex n).injective.comp Sum.inr_injective

theorem defectRoot (h : T.IsHermitian) (hn : ‖T‖ ≤ 1) :
    ∃ S : Mat n, S.IsHermitian ∧ S*S=1-T*T ∧ S*T=T*S := by
  have hp : 0 ≤ T*T := by
    have hv := star_mul_self_nonneg T
    rwa [Matrix.star_eq_conjTranspose,h.eq] at hv
  have hl : T*T ≤ 1 := by
    apply (CStarAlgebra.norm_le_one_iff_of_nonneg _ hp).mp
    exact (norm_mul_le _ _).trans ((mul_le_mul hn hn (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
  have hd : 0 ≤ 1-T*T := sub_nonneg.mpr hl
  refine ⟨CFC.sqrt (1-T*T),isHermitian_iff_isSelfAdjoint.mpr
    (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg _)),CFC.sqrt_mul_sqrt_self _ hd,?_⟩
  have hc : Commute (1-T*T) T :=
    (Commute.one_left T).sub_left ((Commute.refl T).mul_left (Commute.refl T))
  rw [CFC.sqrt_eq_real_sqrt _ hd]
  exact (hc.cfcₙ_real Real.sqrt).eq

-- The block matrix [T,S; S,-T] is an involution. Its positive
-- spectral projection compresses to (1+T)/2 and (1-T)/2.
theorem dilation (h : T.IsHermitian) (hn : ‖T‖ ≤ 1) (hz : ∀ i, T i i=0) :
    ∃ Q : Mat (2*n), Q.IsHermitian ∧ Q*Q=Q ∧ (∀ i, Q i i=1/2) ∧
      Q.submatrix (leftIndex n) (leftIndex n) = (1/2:ℝ) • (1+T) ∧
      Q.submatrix (rightIndex n) (rightIndex n) = (1/2:ℝ) • (1 + -T) := by
  obtain ⟨S,hs,he,hc⟩ := defectRoot h hn
  let B := fromBlocks T S S (-T)
  let A := B.submatrix (doubleIndex n).symm (doubleIndex n).symm
  have hb : B.IsHermitian := by
    unfold B
    rw [IsHermitian,fromBlocks_conjTranspose,h.eq,hs.eq,h.neg.eq]
  have ha := hb.submatrix (doubleIndex n).symm
  have hb' : B*B=1 := by
    unfold B
    rw [fromBlocks_multiply,mul_neg,neg_mul_neg,neg_mul,he,hc]
    simp [fromBlocks_one]
  have ha' : A*A=1 := by
    unfold A
    rw [submatrix_mul_equiv,hb',submatrix_one_equiv]
  have hd (i : Fin (2*n)) : A i i = 0 := by
    unfold A
    rw [submatrix_apply]
    cases (doubleIndex n).symm i <;> simp [B,hz]
  refine ⟨(1/2:ℝ) • (1+A),(isHermitian_one.add ha).smul (by simp [IsSelfAdjoint]),?_,?_,?_,?_⟩
  · rw [smul_mul_assoc,mul_smul_comm,smul_smul,add_mul,mul_add A,ha',one_mul,mul_one,
      add_comm A (1:Mat (2*n)),← two_smul ℝ,smul_smul]
    norm_num
  · intro i
    rw [Matrix.smul_apply,Matrix.add_apply,hd,one_apply_eq,add_zero,Complex.real_smul]
    push_cast
    ring
  · simp only [submatrix_smul,Pi.smul_apply,submatrix_add,Pi.add_apply,submatrix_one _ (leftInjective n)]
    congr 2
    ext i j
    simp [A,B,leftIndex]
  simp only [submatrix_smul,Pi.smul_apply,submatrix_add,Pi.add_apply,submatrix_one _ (rightInjective n)]
  congr 2
  ext i j
  simp [A,B,rightIndex]

def cut (p : Fin n → Prop) [DecidablePred p] (T : Mat n) : Mat n :=
  Matrix.of fun i j => if p i ∧ p j then T i j else 0

variable {p : Fin n → Prop} [DecidablePred p]

theorem cutHermitian (h : T.IsHermitian) : (cut p T).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro i j
  simp only [cut,of_apply]
  by_cases hi : p i <;> by_cases hj : p j <;> simp [hi,hj,h.apply i j]

theorem cutScale (a : ℝ) (T : Mat n) :
    cut p (a • T) = a • cut p T := by
  ext i j
  simp only [cut,of_apply,Matrix.smul_apply]
  split <;> simp

theorem cutPlus (T U : Mat n) : cut p (T+U) = cut p T + cut p U := by
  ext i j
  simp only [cut,of_apply,Matrix.add_apply]
  split <;> simp

theorem cutNeg (T : Mat n) : cut p (-T) = -cut p T := by
  ext i j
  simp only [cut,of_apply,Matrix.neg_apply]
  split <;> simp

theorem cutMultiply (T : Mat n) :
    let D := diagonal (fun i => if p i then (1:ℂ) else 0)
    cut p T = Dᴴ * T * D := by
  intro D
  ext i j
  unfold D
  rw [mul_diagonal,diagonal_conjTranspose,diagonal_mul]
  by_cases hi : p i <;> by_cases hj : p j <;> simp [cut,hi,hj]

theorem cutMonotone (h : T ≤ U) : cut p T ≤ cut p U := by
  rw [Matrix.le_iff] at h ⊢
  rw [cutMultiply,cutMultiply,← sub_mul,← mul_sub]
  exact h.conjTranspose_mul_mul_same _

theorem cutOne (p : Fin n → Prop) [DecidablePred p] : cut p 1 ≤ 1 := by
  have hh := cutMonotone (p:=fun i => ¬ p i) (zero_le_one : (0 : Mat n) ≤ 1)
  have he : cut (fun i => ¬ p i) (1:Mat n) + cut p 1 = 1 := by
    ext i j
    by_cases hi : i=j
    · subst j
      by_cases hp : p i <;> simp [cut,hp]
    simp [cut,Matrix.one_apply_ne hi]
  have hz : cut (fun i => ¬ p i) (0:Mat n) = 0 := by ext;simp [cut]
  rw [hz] at hh
  exact (le_add_of_nonneg_left hh).trans_eq he

theorem cutRestriction {q : Fin m → Prop} [DecidablePred q] (V : Mat m)
    (e : Fin n → Fin m) (hp : ∀ i, p i → q (e i)) :
    cut p ((cut q V).submatrix e e) = cut p (V.submatrix e e) := by
  ext i j
  simp only [cut,of_apply,submatrix_apply]
  split
  next h => rw [ite_eq_left ⟨hp i h.1,hp j h.2⟩]
  next => rfl

theorem shrinkOrder {e : ℝ} (he : 0 ≤ e)
    (hh : cut p ((1/2:ℝ) • (1+T)) ≤ cut p (((1+e)/2) • (1:Mat n))) :
    cut p T ≤ e • (1:Mat n) := by
  rw [cutScale,cutPlus,cutScale] at hh
  have hu := smul_le_smul_of_nonneg_left hh (show (0:ℝ) ≤ 2 by norm_num)
  rw [smul_smul,smul_smul,show (2:ℝ)*(1/2)=1 by norm_num,one_smul,
    show (2:ℝ)*((1+e)/2)=1+e by ring,add_smul,one_smul] at hu
  exact (le_of_add_le_add_left hu).trans (smul_le_smul_of_nonneg_left (cutOne p) he)

theorem oneSided {V : Mat m} (hV : V.IsHermitian) (ι : Fin n → Fin m)
    (hi : Function.Injective ι) (he : V.submatrix ι ι = (1/2:ℝ) • (1+T))
    {q : Fin m → Prop} [DecidablePred q] (hp : ∀ i, p i → q (ι i))
    {e : ℝ} (he' : 0 ≤ e) (hv : ‖cut q V‖ ≤ (1+e)/2) :
    cut p T ≤ e • (1:Mat n) := by
  have hh := (Matrix.le_iff.mp (upperScalar (cutHermitian hV) hv)).submatrix ι
  simp only [submatrix_sub,Pi.sub_apply,submatrix_smul,Pi.smul_apply,submatrix_one _ hi] at hh
  have ht := cutMonotone (p:=p) (Matrix.le_iff.mpr hh)
  rw [cutRestriction V ι hp,he] at ht
  exact shrinkOrder he' ht

def colorPair (r : ℕ) : Fin r × Fin r ≃ Fin (r^2) :=
  finProdFinEquiv.trans (finCongr (pow_two r).symm)

-- Refine the two coordinate colorings simultaneously. Both one-sided
-- estimates hold on each of the resulting at most r^2 color classes.
theorem twoSided (ht : T.IsHermitian) (hn : ‖T‖ ≤ 1) (hz : ∀ i, T i i=0)
    {e : ℝ} (he : 0 < e)
    (hp : ∀ Q : Mat (2*n), Q.IsHermitian → Q*Q=Q → (∀ i, Q i i=1/2) →
      isPaving Q r ((1+e)/2)) :
    ∃ c : Fin n → Fin (r^2), ∀ j, ‖cut (fun i => c i=j) T‖ ≤ e := by
  obtain ⟨Q,hQ,hQ',hd,hl,hr⟩ := dilation ht hn hz
  obtain ⟨c,hc⟩ := hp _ hQ hQ' hd
  have hop : opBound Q 1 := (opEquivalence Q zero_le_one).mpr (projectionNorm hQ hQ')
  have hu (j : Fin r) : ‖cut (fun i => c i=j) Q‖ ≤ (1+e)/2 := by
    apply (opEquivalence _ (by positivity : 0 ≤ (1+e)/2)).mp
    have hh := hc j 1 zero_le_one hop
    rw [mul_one] at hh
    exact hh
  let C (i : Fin n) := colorPair r (c (leftIndex n i),c (rightIndex n i))
  refine ⟨C,?_⟩
  intro j
  have hcolors (i : Fin n) (hi : C i=j) :
      (c (leftIndex n i),c (rightIndex n i)) = (colorPair r).symm j :=
    (colorPair r).eq_symm_apply.mpr hi
  apply normFromBounds (cutHermitian ht) he.le
  · exact oneSided hQ _ (leftInjective n) hl (fun i hi => congrArg Prod.fst (hcolors i hi))
      he.le (hu _)
  rw [← cutNeg]
  exact oneSided hQ _ (rightInjective n) hr (fun i hi => congrArg Prod.snd (hcolors i hi))
    he.le (hu _)

theorem prove_claim_28 : Audit.A2568.claim_28 := by
  intro r h n T ht hz ε
  let U := ‖T‖⁻¹ • T
  have hU : U.IsHermitian := ht.smul (by simp [IsSelfAdjoint])
  have hu : ‖U‖ ≤ 1 := by
    unfold U
    rw [norm_smul,Real.norm_of_nonneg (by positivity)]
    rcases eq_or_ne ‖T‖ 0 with h₀|h₀
    · simp [h₀]
    exact (inv_mul_cancel₀ h₀).le
  have hd (i : Fin n) : U i i=0 := by rw [show U=‖T‖⁻¹ • T from rfl,Matrix.smul_apply,hz,smul_zero]
  have he : ‖T‖ • U = T := by
    by_cases h₀ : T=0
    · simp [h₀]
    exact smul_inv_smul₀ (norm_ne_zero_iff.mpr h₀) _
  obtain ⟨c,hc⟩ := twoSided hU hu hd ε.property
    (r:=r ε) (fun Q hQ hi hj => h n Q hQ hi hj ε)
  refine ⟨c,?_⟩
  intro j b hb hop
  have hn := (opEquivalence _ hb).mp hop
  change opBound (cut (fun i => c i=j) T) (ε.val*b)
  apply (opEquivalence _ (mul_nonneg ε.property.le hb)).mpr
  conv_lhs => rw [← he,cutScale,norm_smul,Real.norm_of_nonneg (norm_nonneg T)]
  rw [mul_comm ε.val]
  exact mul_le_mul hn (hc j) (norm_nonneg _) hb

end Sub.S8311
