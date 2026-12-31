import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fin.Tuple.Basic

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A11393

open Matrix

def cdEigs {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Set ℝ :=
  {l : ℝ | 0 < l ∧ ∃ v : Fin n → ℝ, v ≠ 0 ∧ A.mulVec v = l • v}

noncomputable def cdLen {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  Real.sqrt (x ⬝ᵥ x)

-- [REPAIR] At TeX L292 the radical is missing from the Frobenius
-- norm. Its use in both trace bounds and in the squared norm in CDMN2 fixes it.
noncomputable def cdFrob {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  Real.sqrt (∑ i, ∑ j, (A i j)^2)

noncomputable def cdOp {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  sSup {r : ℝ | ∃ x : Fin n → ℝ, cdLen x = 1 ∧ cdLen (A.mulVec x) = r}

noncomputable def cdObj {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b x : Fin n → ℝ) : ℝ :=
  (x ⬝ᵥ A.mulVec x) / 2 - b ⬝ᵥ x

noncomputable def cdGap {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b x : Fin n → ℝ) : ℝ :=
  cdObj A b x - sInf (Set.range (cdObj A b))

noncomputable def cdProb {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) : ℝ :=
  A i i / A.trace

noncomputable def cdUpdate {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b x : Fin n → ℝ) (i : Fin n) : Fin n → ℝ :=
  x + ((b i - A.mulVec x i) / A i i) • Pi.single i (1 : ℝ)

noncomputable def cdNext {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b : Fin n → ℝ) (g : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : ℝ :=
  ∑ i, cdProb A i * g (cdUpdate A b x i)

theorem cd_symm_pair {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.PosSemidef)
    (x y : Fin n → ℝ) : x ⬝ᵥ A.mulVec y = y ⬝ᵥ A.mulVec x := by
  have ht : Aᵀ = A := hA.isHermitian.isSymm
  simpa only [ht] using dotProduct_transpose_mulVec A x y

theorem cd_gap {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (b s : Fin n → ℝ)
    (hA : A.PosSemidef) (hs : A.mulVec s = b) (x : Fin n → ℝ) :
    cdGap A b x = ((x - s) ⬝ᵥ A.mulVec (x - s)) / 2 := by
  have hdiff (y : Fin n → ℝ) :
      cdObj A b y - cdObj A b s = ((y - s) ⬝ᵥ A.mulVec (y - s)) / 2 := by
    unfold cdObj
    rw [mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub,
      cd_symm_pair A hA s y, hs, dotProduct_comm y b, dotProduct_comm s b]
    ring
  have hmin : IsLeast (Set.range (cdObj A b)) (cdObj A b s) := by
    refine ⟨⟨s, rfl⟩, ?_⟩
    rintro _ ⟨y, rfl⟩
    rw [← sub_nonneg, hdiff]
    apply div_nonneg _ (by norm_num)
    simpa only [star_trivial] using hA.dotProduct_mulVec_nonneg (y - s)
  rw [cdGap, hmin.csInf_eq, hdiff]

theorem cd_line {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (b x : Fin n → ℝ)
    (hA : A.PosSemidef) (i : Fin n) (t : ℝ) :
    cdGap A b (x + t • Pi.single i (1 : ℝ)) =
      cdGap A b x + t * (A.mulVec x i - b i) + t ^ 2 * A i i / 2 := by
  unfold cdGap cdObj
  simp only [mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add,
    smul_dotProduct, dotProduct_smul, smul_eq_mul]
  rw [cd_symm_pair A hA x (Pi.single i 1)]
  simp only [single_one_dotProduct, dotProduct_single_one, mulVec_single_one, col_apply]
  ring

theorem cd_step {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (b s : Fin n → ℝ)
    (hA : A.PosSemidef) (hs : A.mulVec s = b) (ht : 0 < A.trace) (x : Fin n → ℝ) :
    cdNext A b (cdGap A b) x =
      cdGap A b x - ((A.mulVec x - b) ⬝ᵥ (A.mulVec x - b)) / (2 * A.trace) := by
  have hw (i : Fin n) :
      cdProb A i * cdGap A b (cdUpdate A b x i) =
        cdProb A i * cdGap A b x -
          (A.mulVec x - b) i * (A.mulVec x - b) i / (2 * A.trace) := by
    by_cases hi : A i i = 0
    · have he : A.mulVec (Pi.single i (1 : ℝ)) = 0 := by
        apply hA.dotProduct_mulVec_zero_iff.mp
        rw [star_trivial, single_one_dotProduct, mulVec_single_one, col_apply, hi]
      have hz : (A.mulVec x - b) i = 0 := by
        rw [← hs, ← mulVec_sub, ← single_one_dotProduct i (A.mulVec (x - s)),
          cd_symm_pair A hA, he, dotProduct_zero]
      rw [hz]
      simp [cdProb, hi]
    · rw [cdUpdate, cd_line A b x hA, Pi.sub_apply, cdProb]
      field_simp
      ring
  have hp : ∑ i, cdProb A i = 1 := by
    unfold cdProb
    rw [← Finset.sum_div]
    exact div_self ht.ne'
  unfold cdNext
  simp_rw [hw]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hp, one_mul, ← Finset.sum_div]
  rfl

theorem cd_spectral {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.PosSemidef) (ht : 0 < A.trace) :
    ∃ l : ℝ, IsLeast (cdEigs A) l ∧ l ≤ A.trace ∧
      (∀ x : Fin n → ℝ, l * (x ⬝ᵥ A.mulVec x) ≤ A.mulVec x ⬝ᵥ A.mulVec x) ∧
      (A.PosDef → ∀ x : Fin n → ℝ, l * (x ⬝ᵥ x) ≤ x ⬝ᵥ A.mulVec x) := by
  let d := hA.isHermitian.eigenvalues
  have htr : A.trace = ∑ j, d j := hA.isHermitian.trace_eq_sum_eigenvalues
  have hd (j : Fin n) : 0 ≤ d j := hA.eigenvalues_nonneg j
  rw [htr] at ht
  obtain ⟨k, hk, hk'⟩ := (Finset.sum_pos_iff_of_nonneg (fun j _ => hd j)).mp ht
  let s := Finset.univ.filter (fun j => 0 < d j)
  obtain ⟨i, hi, hmin⟩ := s.exists_min_image d ⟨k, Finset.mem_filter.mpr ⟨hk, hk'⟩⟩
  have hle (j : Fin n) (hj : 0 < d j) : d i ≤ d j :=
    hmin j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)
  have hleast : IsLeast (cdEigs A) (d i) := by
    refine ⟨⟨(Finset.mem_filter.mp hi).2, ⇑(hA.isHermitian.eigenvectorBasis i),
      (WithLp.ofLp_eq_zero 2).ne.2 (hA.isHermitian.eigenvectorBasis.orthonormal.ne_zero i),
      hA.isHermitian.mulVec_eigenvectorBasis i⟩, ?_⟩
    rintro r ⟨hr, v, hv, he⟩
    have hs : r ∈ spectrum ℝ A := by
      rw [← Matrix.spectrum_toLin', ← Module.End.hasEigenvalue_iff_mem_spectrum]
      exact Module.End.hasEigenvalue_of_hasEigenvector (x := v)
        ⟨Module.End.mem_eigenspace_iff.mpr he, hv⟩
    rw [hA.isHermitian.spectrum_real_eq_range_eigenvalues] at hs
    obtain ⟨j, rfl⟩ := hs
    exact hle j hr
  refine ⟨d i, hleast, ?_, ?_⟩
  · rw [htr]
    exact Finset.single_le_sum (fun j _ => hd j) (Finset.mem_univ i)
  let U : Matrix (Fin n) (Fin n) ℝ := hA.isHermitian.eigenvectorUnitary
  have hU : Uᵀ * U = 1 := by
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact hA.isHermitian.eigenvectorUnitary.property.1
  have hV : U * Uᵀ = 1 := by
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact hA.isHermitian.eigenvectorUnitary.property.2
  have hdiag : A = U * diagonal d * Uᵀ := by
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact hA.isHermitian.spectral_theorem
  have hiso (x y : Fin n → ℝ) : x ⬝ᵥ y = (Uᵀ *ᵥ x) ⬝ᵥ (Uᵀ *ᵥ y) := by
    rw [dotProduct_mulVec, vecMul_mulVec, transpose_transpose, hV, vecMul_one]
  have hact (x : Fin n → ℝ) : Uᵀ *ᵥ (A *ᵥ x) = diagonal d *ᵥ (Uᵀ *ᵥ x) := by
    rw [mulVec_mulVec, mulVec_mulVec, hdiag, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hU, one_mul]
  constructor
  · intro x
    rw [hiso x (A *ᵥ x), hiso (A *ᵥ x) (A *ᵥ x), hact]
    simp only [dotProduct, mulVec_diagonal, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    let y := (Uᵀ *ᵥ x) j
    rcases (hd j).eq_or_lt with hj | hj
    · simp [← hj]
    calc
      _ = d i * (d j * (y * y)) := by dsimp [y]; ring
      _ ≤ d j * (d j * (y * y)) :=
        mul_le_mul_of_nonneg_right (hle j hj) (mul_nonneg hj.le (mul_self_nonneg y))
      _ = _ := by dsimp [y]; ring
  · intro hp x
    rw [hiso x x, hiso x (A *ᵥ x), hact]
    simp only [dotProduct, mulVec_diagonal, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [mul_left_comm ((Uᵀ *ᵥ x) j) (d j)]
    exact mul_le_mul_of_nonneg_right (hle j (hp.eigenvalues_pos j)) (mul_self_nonneg _)

theorem cd_len_sq {n : ℕ} (x : Fin n → ℝ) : (cdLen x)^2 = x ⬝ᵥ x :=
  Real.sq_sqrt (Finset.sum_nonneg fun i _ => mul_self_nonneg (x i))

theorem cd_len_scale {n : ℕ} (x : Fin n → ℝ) (t : ℝ) (ht : 0 ≤ t) :
    cdLen (t • x) = t * cdLen x := by
  unfold cdLen
  rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc,
    Real.sqrt_mul (mul_self_nonneg t), Real.sqrt_mul_self ht]

theorem cd_left {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hp : A.PosDef)
    (z : Fin n → ℝ) : A.mulVec (A⁻¹.mulVec z) = z := by
  rw [mulVec_mulVec, mul_nonsing_inv A (A.isUnit_iff_isUnit_det.mp hp.isUnit), one_mulVec]

theorem cd_inverse {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hp : A.PosDef)
    (l : ℝ) (he : l ∈ cdEigs A)
    (hr : ∀ x : Fin n → ℝ, l * (x ⬝ᵥ A.mulVec x) ≤ A.mulVec x ⬝ᵥ A.mulVec x)
    (hq : ∀ x : Fin n → ℝ, l * (x ⬝ᵥ x) ≤ x ⬝ᵥ A.mulVec x) :
    cdOp A⁻¹ = 1 / l := by
  obtain ⟨hl, v, hv, hev⟩ := he
  have hlen : 0 < cdLen v := by
    apply Real.sqrt_pos.2
    exact lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg (v i))
      (Ne.symm (mt dotProduct_self_eq_zero.mp hv))
  let u := (cdLen v)⁻¹ • v
  have hu : cdLen u = 1 := by
    rw [show u = _ from rfl, cd_len_scale v _ (inv_nonneg.mpr hlen.le),
      inv_mul_cancel₀ hlen.ne']
  have heu : A.mulVec u = l • u := by
    unfold u
    rw [mulVec_smul, hev, smul_comm]
  have hiu : A⁻¹.mulVec u = (1 / l) • u := by
    apply hp.mulVec_injective
    rw [cd_left hp, mulVec_smul, heu, smul_smul, one_div, inv_mul_cancel₀ hl.ne', one_smul]
  apply IsGreatest.csSup_eq
  constructor
  · exact ⟨u, hu, by rw [hiu, cd_len_scale u _ (by positivity), hu, mul_one]⟩
  · rintro _ ⟨y, hy, rfl⟩
    let z := A⁻¹.mulVec y
    have hsq : (l * cdLen z)^2 ≤ 1^2 := by
      rw [mul_pow, cd_len_sq, sq l, mul_assoc]
      calc
        _ ≤ l * (z ⬝ᵥ A.mulVec z) := mul_le_mul_of_nonneg_left (hq z) hl.le
        _ ≤ A.mulVec z ⬝ᵥ A.mulVec z := hr z
        _ = 1^2 := by rw [← cd_len_sq, show A.mulVec z = y from cd_left hp y, hy]
    rw [le_div_iff₀ hl, mul_comm]
    exact le_of_sq_le_sq hsq zero_le_one

theorem cdN_bdd {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    BddAbove {r : ℝ | ∃ x : Fin n → ℝ, cdLen x = 1 ∧ cdLen (A.mulVec x) = r} := by
  refine ⟨cdFrob A, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have hx' : ∑ j, (x j)^2 = 1 := by
    simpa only [sq, dotProduct] using Real.sqrt_eq_one.mp hx
  apply Real.sqrt_le_sqrt
  unfold dotProduct
  apply Finset.sum_le_sum
  intro i _
  rw [← sq]
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (A i) x
  rw [hx', mul_one] at h
  exact h

theorem cd_norms {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    A.trace ≤ Real.sqrt (n : ℝ) * cdFrob A ∧
    Real.sqrt (n : ℝ) * cdFrob A ≤ (n : ℝ) * cdOp A := by
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
  rw [cdFrob, ← Real.sqrt_mul hn]
  constructor
  · apply Real.le_sqrt_of_sq_le
    calc
      A.trace ^ 2 ≤ (n : ℝ) * ∑ i, (A i i)^2 := by
        change (∑ i, A i i) ^ 2 ≤ _
        simpa using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
          (fun _ : Fin n => (1 : ℝ)) (fun i => A i i)
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ hn
        apply Finset.sum_le_sum
        intro i _
        exact Finset.single_le_sum (f := fun j => (A i j)^2)
          (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  · have hcol (j : Fin n) : 0 ≤ cdOp A ∧ ∑ i, (A i j)^2 ≤ (cdOp A)^2 := by
      have he : cdLen (Pi.single j 1) = 1 := by
        rw [cdLen, dotProduct_single_one, Pi.single_eq_same, Real.sqrt_one]
      have h : cdLen (A.mulVec (Pi.single j 1)) ≤ cdOp A :=
        le_csSup (cdN_bdd A) ⟨_, he, rfl⟩
      rw [mulVec_single_one, cdLen, dotProduct] at h
      apply Real.sqrt_le_iff.mp
      simp only [sq]
      exact h
    apply Real.sqrt_le_iff.mpr
    constructor
    · simpa using (Finset.sum_nonneg (s := Finset.univ) (f := fun _ : Fin n => cdOp A)
        (fun j _ => (hcol j).1))
    · rw [Finset.sum_comm, mul_pow, sq (n : ℝ), mul_assoc]
      apply mul_le_mul_of_nonneg_left _ hn
      simpa using (Finset.sum_le_sum (s := Finset.univ) (fun j _ => (hcol j).2))

-- A history of length j lists j independent draws in chronological order.
noncomputable def cdWeight {n j : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (w : Fin j → Fin n) : ℝ :=
  ∏ k, cdProb A (w k)

noncomputable def cdState {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b x₀ : Fin n → ℝ) : (j : ℕ) → (Fin j → Fin n) → (Fin n → ℝ)
  | 0, _ => x₀
  | j + 1, w => cdUpdate A b (cdState A b x₀ j (Fin.init w)) (w (Fin.last j))

noncomputable def cdMean {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (j : ℕ) (f : (Fin j → Fin n) → ℝ) : ℝ :=
  ∑ w, cdWeight A w * f w

-- Test against every function of the current state. On the finite sample
-- space this is the defining identity for a conditional expectation.
def cdConditional {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b x₀ : Fin n → ℝ) (j : ℕ) (g G : (Fin n → ℝ) → ℝ) : Prop :=
  ∀ t : (Fin n → ℝ) → ℝ,
    cdMean A (j + 1) (fun w => t (cdState A b x₀ j (Fin.init w)) *
        g (cdState A b x₀ (j + 1) w)) =
      cdMean A j (fun w => t (cdState A b x₀ j w) * G (cdState A b x₀ j w))

theorem cd_prob_sum {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (ht : 0 < A.trace) :
    ∑ i, cdProb A i = 1 := by
  unfold cdProb
  rw [← Finset.sum_div]
  exact div_self ht.ne'

theorem cd_extend {n j : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (f : (Fin j → Fin n) → Fin n → ℝ) :
    cdMean A (j + 1) (fun w => f (Fin.init w) (w (Fin.last j))) =
      cdMean A j (fun w => ∑ i, cdProb A i * f w i) := by
  unfold cdMean
  rw [← (Fin.snocEquiv (fun _ : Fin (j + 1) => Fin n)).sum_comp,
    Fintype.sum_prod_type_right]
  apply Finset.sum_congr rfl
  intro w _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Fin.snocEquiv_apply, Fin.init_snoc, Fin.snoc_last, cdWeight,
    Fin.prod_univ_castSucc, Fin.snoc_castSucc, mul_assoc]

theorem cd_cond {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b x₀ : Fin n → ℝ) (j : ℕ) (g : (Fin n → ℝ) → ℝ) :
    cdConditional A b x₀ j g (cdNext A b g) := by
  intro t
  let f := fun (w : Fin j → Fin n) (i : Fin n) =>
    t (cdState A b x₀ j w) * g (cdUpdate A b (cdState A b x₀ j w) i)
  change cdMean A (j + 1) (fun w => f (Fin.init w) (w (Fin.last j))) = _
  rw [cd_extend A f]
  simp only [cdNext, Finset.mul_sum, f, mul_left_comm (cdProb A _) (t _)]

theorem cd_normalized {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (ht : 0 < A.trace) (j : ℕ) : cdMean A j (fun _ => 1) = 1 := by
  induction j with
  | zero => simp [cdMean, cdWeight]
  | succ j ih =>
    rw [cd_extend A (fun (_ : Fin j → Fin n) _ => 1)]
    simpa only [mul_one, cd_prob_sum A ht] using ih

theorem cd_geometric {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b x₀ : Fin n → ℝ) (hA : A.PosSemidef) (ht : 0 < A.trace)
    (g : (Fin n → ℝ) → ℝ) (r : ℝ) (hr : 0 ≤ r) (hg : ∀ x, cdNext A b g x ≤ r * g x)
    (j : ℕ) : cdMean A j (fun w => g (cdState A b x₀ j w)) ≤ r ^ j * g x₀ := by
  induction j with
  | zero => simp [cdMean, cdWeight, cdState]
  | succ j ih =>
    have he := cd_cond A b x₀ j g (fun _ => 1)
    simp only [one_mul] at he
    rw [he, pow_succ', mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ih hr)
    unfold cdMean
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro w _
    rw [mul_left_comm r]
    apply mul_le_mul_of_nonneg_left (hg _)
    exact Finset.prod_nonneg fun i _ => div_nonneg hA.diag_nonneg ht.le

noncomputable def cdScaled {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  cdFrob A * cdOp A⁻¹

noncomputable def cdRelative {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  cdOp A * cdOp A⁻¹

noncomputable def cdError {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b x : Fin n → ℝ) : ℝ :=
  let d := x - A⁻¹.mulVec b
  (Real.sqrt (d ⬝ᵥ A.mulVec d))^2

-- Both a pointwise conditional bound and its iteration under the product law.
def cdRate {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ)
    (g : (Fin n → ℝ) → ℝ) (r : ℝ) : Prop :=
  (∀ x, cdNext A b g x ≤ r * g x) ∧
  ∀ (x₀ : Fin n → ℝ) (j : ℕ),
    cdConditional A b x₀ j g (cdNext A b g) ∧
    cdMean A j (fun w => g (cdState A b x₀ j w)) ≤ r ^ j * g x₀

-- LC1 and its positive definite specialization.
-- [REPAIR] We also prove probability normalization and support, existence of the least
-- positive eigenvalue, the rate range, pointwise and iterated bounds, and the positive
-- definite norm and error identities.
def claim_1 : Prop :=
  ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ),
    A.PosSemidef → (∃ s, A.mulVec s = b) →
    -- [REPAIR] The probability law aᵢᵢ / tr A requires positive trace.
    0 < A.trace →
    (∀ i, 0 ≤ cdProb A i ∧ (0 < cdProb A i → 0 < A i i)) ∧
    (∑ i, cdProb A i) = 1 ∧
    (∀ j, cdMean A j (fun _ => 1) = 1) ∧
    ∃ l : ℝ, IsLeast (cdEigs A) l ∧
      0 ≤ 1 - l / A.trace ∧ 1 - l / A.trace < 1 ∧
      cdRate A b (cdGap A b) (1 - l / A.trace) ∧
      (A.PosDef →
        cdOp A⁻¹ = 1 / l ∧
        (∀ x, cdError A b x = 2 * cdGap A b x) ∧
        cdRate A b (cdError A b) (1 - 1 / (cdOp A⁻¹ * A.trace)) ∧
        1 - 1 / (cdOp A⁻¹ * A.trace) ≤ 1 - 1 / (Real.sqrt (n : ℝ) * cdScaled A) ∧
        1 - 1 / (Real.sqrt (n : ℝ) * cdScaled A) ≤ 1 - 1 / ((n : ℝ) * cdRelative A))

theorem cd_rate_of_next {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ)
    (hA : A.PosSemidef) (ht : 0 < A.trace) (g : (Fin n → ℝ) → ℝ)
    (r : ℝ) (hr : 0 ≤ r) (hg : ∀ x, cdNext A b g x ≤ r * g x) : cdRate A b g r :=
  ⟨hg, fun x₀ j => ⟨cd_cond A b x₀ j g, cd_geometric A b x₀ hA ht g r hr hg j⟩⟩

theorem cd_condition_rates {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (ht : 0 < A.trace) (hinv : 0 < cdOp A⁻¹) :
    1 - 1 / (cdOp A⁻¹ * A.trace) ≤ 1 - 1 / (Real.sqrt (n : ℝ) * cdScaled A) ∧
    1 - 1 / (Real.sqrt (n : ℝ) * cdScaled A) ≤ 1 - 1 / ((n : ℝ) * cdRelative A) := by
  obtain ⟨hlo, hhi⟩ := cd_norms A
  have h₁ : cdOp A⁻¹ * A.trace ≤ Real.sqrt (n : ℝ) * cdScaled A := by
    rw [cdScaled, ← mul_assoc, mul_comm (cdOp A⁻¹)]
    exact mul_le_mul_of_nonneg_right hlo hinv.le
  have h₂ : Real.sqrt (n : ℝ) * cdScaled A ≤ (n : ℝ) * cdRelative A := by
    rw [cdScaled, cdRelative, ← mul_assoc, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hhi hinv.le
  have h₀ := mul_pos hinv ht
  exact ⟨sub_le_sub_left (one_div_le_one_div_of_le h₀ h₁) _,
    sub_le_sub_left (one_div_le_one_div_of_le (h₀.trans_le h₁) h₂) _⟩

theorem cd_gap_bound {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b s : Fin n → ℝ) (hA : A.PosSemidef) (hs : A.mulVec s = b) (ht : 0 < A.trace)
    (l : ℝ) (hr : ∀ x : Fin n → ℝ, l * (x ⬝ᵥ A.mulVec x) ≤ A.mulVec x ⬝ᵥ A.mulVec x)
    (x : Fin n → ℝ) :
    cdNext A b (cdGap A b) x ≤ (1 - l / A.trace) * cdGap A b x := by
  have h := hr (x - s)
  rw [mulVec_sub, hs] at h
  rw [cd_step A b s hA hs ht, cd_gap A b s hA hs, mulVec_sub, hs]
  field_simp
  linarith

theorem cd_error_twice {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b : Fin n → ℝ) (hp : A.PosDef) (x : Fin n → ℝ) :
    cdError A b x = 2 * cdGap A b x := by
  have hq (d : Fin n → ℝ) : 0 ≤ d ⬝ᵥ A.mulVec d := by
    simpa only [star_trivial] using hp.posSemidef.dotProduct_mulVec_nonneg d
  rw [cd_gap A b _ hp.posSemidef (cd_left hp b)]
  unfold cdError
  dsimp only
  rw [Real.sq_sqrt (hq _)]
  ring

theorem cd_error_bound {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ)
    (hp : A.PosDef) (r : ℝ) (hg : ∀ x, cdNext A b (cdGap A b) x ≤ r * cdGap A b x)
    (x : Fin n → ℝ) : cdNext A b (cdError A b) x ≤ r * cdError A b x := by
  have h : cdNext A b (cdError A b) x = 2 * cdNext A b (cdGap A b) x := by
    unfold cdNext
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [cd_error_twice A b hp, mul_left_comm]
  rw [h, cd_error_twice A b hp, mul_left_comm r]
  exact mul_le_mul_of_nonneg_left (hg x) (by norm_num)

theorem prove_claim_1 : claim_1 := by
  rintro n A b hA ⟨s, hs⟩ ht
  obtain ⟨l, hleast, htr, hr, hq⟩ := cd_spectral A hA ht
  have hl := hleast.1.1
  have hrate : 0 ≤ 1 - l / A.trace := sub_nonneg.mpr ((div_le_one ht).mpr htr)
  have hg := cd_gap_bound A b s hA hs ht l hr
  refine ⟨?_, cd_prob_sum A ht, cd_normalized A ht, l, hleast, hrate,
    sub_lt_self 1 (div_pos hl ht), cd_rate_of_next A b hA ht _ _ hrate hg, ?_⟩
  · intro i
    refine ⟨div_nonneg hA.diag_nonneg ht.le, ?_⟩
    intro hi
    exact (div_pos_iff_of_pos_right ht).mp hi
  · intro hp
    have hi := cd_inverse A hp l hleast.1 hr (hq hp)
    have hinv : 0 < cdOp A⁻¹ := hi.symm ▸ div_pos one_pos hl
    refine ⟨hi, cd_error_twice A b hp, ?_, cd_condition_rates A ht hinv⟩
    have heq : 1 / (cdOp A⁻¹ * A.trace) = l / A.trace := by
      rw [hi]
      field_simp
    rw [heq]
    exact cd_rate_of_next A b hA ht _ _ hrate (cd_error_bound A b hp _ hg)

end Audit.A11393
