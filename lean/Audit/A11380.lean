import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A11380

open scoped InnerProductSpace
open Matrix

variable {A B E : Type} [Fintype A] [Fintype B]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

-- A indexes the active dictionary, B its complement. Together they index all p columns.
noncomputable def synth (D : A → E) (x : A → ℝ) : E :=
  ∑ i, x i • D i

noncomputable def gramBlock (F : B → E) (D : A → E) : Matrix B A ℝ :=
  Matrix.of fun j i => ⟪F j, D i⟫_ℝ

noncomputable def mass (x : A → ℝ) : ℝ := ∑ i, |x i|

def admissible (L : ℝ) (x : A → ℝ) (y : B → ℝ) : Prop :=
  mass x ≠ 0 ∧ mass y ≤ L * mass x

def coneValues (D : A → E) (F : B → E) (L : ℝ) : Set ℝ :=
  {r | ∃ (x : A → ℝ) (y : B → ℝ), admissible L x y ∧
    (Fintype.card A : ℝ) * ‖synth D x + synth F y‖ ^ 2 / (mass x) ^ 2 = r}

noncomputable def compatibilitySq (D : A → E) (F : B → E) (L : ℝ) : ℝ :=
  sInf (coneValues D F L)

def activeSpectrum (D : A → E) : Set ℝ :=
  {r | ∃ x : A → ℝ, x ≠ 0 ∧ (gramBlock D D).mulVec x = r • x}

noncomputable def lambdaSq (D : A → E) : ℝ := sInf (activeSpectrum D)

noncomputable def offResponse [DecidableEq A] (D : A → E) (F : B → E) (t : A → ℝ) : B → ℝ :=
  (gramBlock F D).mulVec ((gramBlock D D)⁻¹.mulVec t)

-- The ordinary finite Pi norm is the sup norm, including norm zero for the empty product.
noncomputable def cubeValues [DecidableEq A] (D : A → E) (F : B → E) : Set ℝ :=
  (fun t => ‖offResponse D F t‖) '' Metric.closedBall 0 1

noncomputable def theta [DecidableEq A] (D : A → E) (F : B → E) : ℝ :=
  sSup (cubeValues D F)

-- Theorem 9.1. At N = s the only superset of S of size at most s is S itself.
def claim_1 : Prop :=
  ∀ (I J V : Type) [Fintype I] [Fintype J] [DecidableEq I]
    -- [REPAIR] Nonempty support is implicit in the smallest eigenvalue and cone minimum.
    -- [REPAIR] Any real inner product space is allowed. Each real L²(Q) supplies these structures.
    [Nonempty I] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (D : I → V) (F : J → V) (L : ℝ),
    IsUnit (gramBlock D D).det → theta D F < 1 / L →
    (1 - L * theta D F) ^ 2 * lambdaSq D ≤ compatibilitySq D F L

theorem gram_eval {C : Type} (D : A → E) (F : C → E) (x : A → ℝ) (j : C) :
    (gramBlock F D).mulVec x j = ⟪F j, synth D x⟫_ℝ := by
  simp only [Matrix.mulVec, dotProduct, gramBlock, Matrix.of_apply, synth, inner_sum,
    real_inner_smul_right, mul_comm]

theorem synth_inner (D : A → E) (x : A → ℝ) (z : E) :
    ⟪synth D x, z⟫_ℝ = ∑ i, x i * ⟪D i, z⟫_ℝ := by
  simp only [synth, sum_inner, real_inner_smul_left]

theorem energy_identity (D : A → E) (x : A → ℝ) :
    ‖synth D x‖ ^ 2 = dotProduct x ((gramBlock D D).mulVec x) := by
  rw [← real_inner_self_eq_norm_sq, synth_inner]
  simp only [dotProduct, gram_eval]

theorem gram_quadratic [DecidableEq A] (D : A → E) (x : EuclideanSpace ℝ A) :
    ⟪(gramBlock D D).toEuclideanLin x, x⟫_ℝ = ‖synth D x.ofLp‖ ^ 2 := by
  rw [energy_identity, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  rfl

theorem lower_eigenvalue [Nonempty A] (D : A → E) :
    IsLeast (activeSpectrum D) (lambdaSq D) ∧
    ∀ x : A → ℝ, lambdaSq D * (∑ i, x i ^ 2) ≤ ‖synth D x‖ ^ 2 := by
  classical
  let q : {x : EuclideanSpace ℝ A // x ≠ 0} → ℝ :=
    fun x => ‖synth D x.val.ofLp‖ ^ 2 / ‖x.val‖ ^ 2
  have hq : BddBelow (Set.range q) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨x, rfl⟩
    exact div_nonneg (sq_nonneg _) (sq_nonneg _)
  have hbound (x : A → ℝ) : iInf q * (∑ i, x i ^ 2) ≤ ‖synth D x‖ ^ 2 := by
    by_cases hx : x = 0
    · simp [hx, synth]
    let z : EuclideanSpace ℝ A := WithLp.toLp 2 x
    have hz : z ≠ 0 := by simpa [z] using hx
    have h := ciInf_le hq (⟨z, hz⟩ : {x : EuclideanSpace ℝ A // x ≠ 0})
    have h' := (le_div_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr hz))).mp h
    rw [EuclideanSpace.real_norm_sq_eq] at h'
    exact h'
  have hm : IsLeast (activeSpectrum D) (iInf q) := by
    constructor
    · have hsym : (gramBlock D D).toEuclideanLin.IsSymmetric := by
        apply Matrix.isSymmetric_toEuclideanLin_iff.mpr
        ext i j
        simp only [Matrix.conjTranspose_apply, star_trivial, gramBlock, Matrix.of_apply]
        exact real_inner_comm _ _
      have hev : Module.End.HasEigenvalue (gramBlock D D).toEuclideanLin (iInf q) := by
        simpa only [RCLike.re_to_real, RCLike.ofReal_real_eq_id, id_eq, gram_quadratic, q] using!
          hsym.hasEigenvalue_iInf_of_finiteDimensional
      obtain ⟨v, hv⟩ := hev.exists_hasEigenvector
      exact ⟨v.ofLp, fun h => hv.2 ((WithLp.ofLp_eq_zero 2).mp h),
        congrArg WithLp.ofLp hv.apply_eq_smul⟩
    · rintro r ⟨x, hx, he⟩
      have h := hbound x
      rw [energy_identity, he, dotProduct_smul, smul_eq_mul] at h
      have ht : 0 < ∑ i, x i ^ 2 := by
        let z : EuclideanSpace ℝ A := WithLp.toLp 2 x
        have hz : z ≠ 0 := by simpa [z] using hx
        have ht := sq_pos_of_pos (norm_pos_iff.mpr hz)
        rw [EuclideanSpace.real_norm_sq_eq] at ht
        exact ht
      apply le_of_mul_le_mul_right _ ht
      simpa only [dotProduct, sq] using h
  unfold lambdaSq
  rw [hm.csInf_eq]
  exact ⟨hm, hbound⟩

theorem theta_max [DecidableEq A] (D : A → E) (F : B → E) :
    IsGreatest (cubeValues D F) (theta D F) := by
  have h : Continuous (offResponse D F) :=
    ((gramBlock F D).mulVecLin.continuous_of_finiteDimensional).comp
      ((gramBlock D D)⁻¹.mulVecLin.continuous_of_finiteDimensional)
  have hc : IsCompact (cubeValues D F) :=
    (isCompact_closedBall _ _).image h.norm
  have hn : (cubeValues D F).Nonempty :=
    ⟨_, 0, Metric.mem_closedBall_self zero_le_one, rfl⟩
  obtain ⟨c, h⟩ := hc.exists_isGreatest hn
  unfold theta
  rw [h.csSup_eq]
  exact h

theorem theta_nonneg [DecidableEq A] (D : A → E) (F : B → E) : 0 ≤ theta D F :=
  (norm_nonneg (offResponse D F 0)).trans
    ((theta_max D F).2 ⟨0, Metric.mem_closedBall_self zero_le_one, rfl⟩)

theorem mass_nonneg (x : A → ℝ) : 0 ≤ mass x :=
  Finset.sum_nonneg (fun _ _ => abs_nonneg _)

theorem sup_le_mass (x : A → ℝ) : ‖x‖ ≤ mass x := by
  refine (pi_norm_le_iff_of_nonneg (mass_nonneg x)).mpr (fun i => ?_)
  rw [Real.norm_eq_abs]
  exact Finset.single_le_sum (f := fun j => |x j|) (fun _ _ => abs_nonneg _)
    (Finset.mem_univ i)

theorem mass_continuous : Continuous (mass (A := A)) := by
  unfold mass
  exact continuous_finsetSum _ fun i _ => (continuous_apply i).abs

theorem synth_continuous (D : A → E) : Continuous (synth D) := by
  unfold synth
  exact continuous_finsetSum _ fun i _ => (continuous_apply i).smul continuous_const

theorem scale_mass (x : A → ℝ) (a : ℝ) (ha : 0 ≤ a) : mass (a • x) = a * mass x := by
  simp only [mass, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg ha, Finset.mul_sum]

theorem scale_synth (D : A → E) (x : A → ℝ) (a : ℝ) :
    synth D (a • x) = a • synth D x := by
  simp only [synth, Pi.smul_apply, smul_eq_mul, Finset.smul_sum, mul_smul]

def unitSlice (A B : Type) [Fintype A] [Fintype B] (L : ℝ) : Set ((A → ℝ) × (B → ℝ)) :=
  {z | mass z.1 = 1 ∧ mass z.2 ≤ L}

theorem slice_compact (L : ℝ) : IsCompact (unitSlice A B L) := by
  apply ((isCompact_closedBall (0 : A → ℝ) 1).prod
    (isCompact_closedBall (0 : B → ℝ) L)).of_isClosed_subset
  · exact (isClosed_eq (mass_continuous.comp continuous_fst) continuous_const).inter
      (isClosed_le (mass_continuous.comp continuous_snd) continuous_const)
  · rintro ⟨x,y⟩ ⟨hx,hy⟩
    change mass x = 1 at hx
    change mass y ≤ L at hy
    constructor
    · simpa only [Metric.mem_closedBall, dist_zero_right] using (sup_le_mass x).trans hx.le
    · simpa only [Metric.mem_closedBall, dist_zero_right] using (sup_le_mass y).trans hy

theorem slice_nonempty [Nonempty A] {L : ℝ} (hL : 0 ≤ L) :
    (unitSlice A B L).Nonempty := by
  classical
  obtain ⟨i⟩ := ‹Nonempty A›
  refine ⟨(fun j => if j = i then 1 else 0, 0), ?_, ?_⟩
  · simp [mass, apply_ite abs]
  · simpa [mass] using hL

theorem normalized_values (D : A → E) (F : B → E) (L : ℝ) :
    coneValues D F L =
      (fun z => (Fintype.card A : ℝ) * ‖synth D z.1 + synth F z.2‖ ^ 2) '' unitSlice A B L := by
  ext r
  constructor
  · rintro ⟨x, y, ⟨hx, hy⟩, rfl⟩
    have hpos := (mass_nonneg x).lt_of_ne (Ne.symm hx)
    have hi := (inv_pos.mpr hpos).le
    refine ⟨((mass x)⁻¹ • x, (mass x)⁻¹ • y), ⟨?_, ?_⟩, ?_⟩
    · exact (scale_mass x _ hi).trans (inv_mul_cancel₀ hx)
    · change mass ((mass x)⁻¹ • y) ≤ L
      rw [scale_mass y _ hi]
      calc
        _ ≤ (mass x)⁻¹ * (L * mass x) := mul_le_mul_of_nonneg_left hy hi
        _ = L := by rw [mul_left_comm, inv_mul_cancel₀ hx, mul_one]
    · dsimp only
      rw [scale_synth, scale_synth, ← smul_add, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg hi, mul_pow, inv_pow, div_eq_mul_inv]
      ring
  · rintro ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
    change mass x = 1 at hx
    change mass y ≤ L at hy
    refine ⟨x, y, ⟨by simp [hx], by simpa [hx] using hy⟩, ?_⟩
    simp [hx]

theorem compatibility_min [Nonempty A] (D : A → E) (F : B → E) {L : ℝ} (hL : 0 ≤ L) :
    IsLeast (coneValues D F L) (compatibilitySq D F L) := by
  have hc : IsCompact (coneValues D F L) := by
    rw [normalized_values]
    apply (slice_compact L).image
    exact continuous_const.mul ((((synth_continuous D).comp continuous_fst).add
      ((synth_continuous F).comp continuous_snd)).norm.pow 2)
  have hn : (coneValues D F L).Nonempty := by
    rw [normalized_values]
    exact (slice_nonempty hL).image _
  obtain ⟨c, h⟩ := hc.exists_isLeast hn
  unfold compatibilitySq
  rw [h.csInf_eq]
  exact h

theorem lambda_pos [DecidableEq A] [Nonempty A] (D : A → E) (hG : IsUnit (gramBlock D D).det) :
    0 < lambdaSq D := by
  obtain ⟨x, hx, he⟩ := (lower_eigenvalue D).1.1
  have hf : synth D x ≠ 0 := by
    intro h
    have hz : (gramBlock D D).mulVec x = 0 := by
      funext i
      simp [gram_eval, h]
    apply hx
    calc
      x = ((gramBlock D D)⁻¹).mulVec ((gramBlock D D).mulVec x) := by
        rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hG, Matrix.one_mulVec]
      _ = 0 := by rw [hz, Matrix.mulVec_zero]
  have hp := sq_pos_of_pos (norm_pos_iff.mpr hf)
  rw [energy_identity, he, dotProduct_smul, smul_eq_mul] at hp
  exact pos_of_mul_pos_left hp (Finset.sum_nonneg fun i _ => mul_self_nonneg (x i))

noncomputable def signs (x : A → ℝ) : A → ℝ :=
  fun i => if 0 ≤ x i then 1 else -1

theorem signs_in_cube (x : A → ℝ) : signs x ∈ Metric.closedBall (0 : A → ℝ) 1 := by
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  unfold signs
  split <;> simp

theorem signs_pair {C : Type} (x : C → ℝ) (i : C) : x i * signs x i = |x i| := by
  unfold signs
  split
  · rename_i h
    rw [mul_one, abs_of_nonneg h]
  · rename_i h
    rw [mul_neg_one, abs_of_neg (lt_of_not_ge h)]

theorem signs_sq (x : A → ℝ) : ∑ i, (signs x i) ^ 2 = (Fintype.card A : ℝ) := by
  have h (i : A) : (signs x i) ^ 2 = 1 := by
    unfold signs
    split <;> simp
  simp [h]

noncomputable def dualCoeffs [DecidableEq A] (D : A → E) (x : A → ℝ) : A → ℝ :=
  (gramBlock D D)⁻¹.mulVec (signs x)

noncomputable def dualVector [DecidableEq A] (D : A → E) (x : A → ℝ) : E :=
  synth D (dualCoeffs D x)

theorem active_pair [DecidableEq A] (D : A → E) (hG : IsUnit (gramBlock D D).det) (x z : A → ℝ) :
    ⟪synth D z, dualVector D x⟫_ℝ = ∑ i, z i * signs x i := by
  have h : (gramBlock D D).mulVec (dualCoeffs D x) = signs x := by
    unfold dualCoeffs
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hG, Matrix.one_mulVec]
  rw [synth_inner]
  simp only [dualVector, ← gram_eval, h]

theorem dual_energy [DecidableEq A] [Nonempty A] (D : A → E) (hG : IsUnit (gramBlock D D).det)
    (x : A → ℝ) :
    lambdaSq D * ‖dualVector D x‖ ^ 2 ≤ (Fintype.card A : ℝ) := by
  let u := dualCoeffs D x
  let w := dualVector D x
  have hw : ‖w‖ ^ 2 = ∑ i, u i * signs x i := by
    rw [← real_inner_self_eq_norm_sq]
    exact active_pair D hG x u
  have hc : (‖w‖ ^ 2) ^ 2 ≤ (∑ i, u i ^ 2) * (Fintype.card A : ℝ) := by
    rw [hw, ← signs_sq x]
    exact Finset.sum_mul_sq_le_sq_mul_sq _ u (signs x)
  by_cases h : w = 0
  · change lambdaSq D * ‖w‖ ^ 2 ≤ (Fintype.card A : ℝ)
    simp [h]
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos (norm_pos_iff.mpr h))
  calc
    _ = lambdaSq D * (‖w‖ ^ 2) ^ 2 := by rw [mul_assoc, sq (‖w‖ ^ 2)]
    _ ≤ lambdaSq D * ((∑ i, u i ^ 2) * (Fintype.card A : ℝ)) :=
      mul_le_mul_of_nonneg_left hc (lambda_pos D hG).le
    _ = (lambdaSq D * ∑ i, u i ^ 2) * (Fintype.card A : ℝ) := by rw [mul_assoc]
    _ ≤ ‖w‖ ^ 2 * (Fintype.card A : ℝ) :=
      mul_le_mul_of_nonneg_right ((lower_eigenvalue D).2 u) (Nat.cast_nonneg _)
    _ = _ := mul_comm _ _

theorem off_pair [DecidableEq A] (D : A → E) (F : B → E) (x : A → ℝ) (y : B → ℝ) :
    |⟪synth F y, dualVector D x⟫_ℝ| ≤ mass y * theta D F := by
  have h : ‖offResponse D F (signs x)‖ ≤ theta D F :=
    (theta_max D F).2 ⟨signs x, signs_in_cube x, rfl⟩
  rw [synth_inner, mass, Finset.sum_mul]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro j _
  rw [abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  have hj := (norm_le_pi_norm (offResponse D F (signs x)) j).trans h
  rw [Real.norm_eq_abs, offResponse, gram_eval] at hj
  exact hj

theorem pointwise_bound [DecidableEq A] [Nonempty A] (D : A → E) (F : B → E) {L : ℝ}
    (hL : 0 < L) (hG : IsUnit (gramBlock D D).det) (hθ : theta D F < 1 / L)
    (x : A → ℝ) (y : B → ℝ) (hxy : admissible L x y) :
    (1 - L * theta D F) ^ 2 * lambdaSq D ≤
      (Fintype.card A : ℝ) * ‖synth D x + synth F y‖ ^ 2 / (mass x) ^ 2 := by
  let f := synth D x + synth F y
  let w := dualVector D x
  have hθ' : 0 < 1 - L * theta D F := by
    rw [sub_pos, mul_comm]
    exact (lt_div_iff₀ hL).mp hθ
  have hsign : ⟪synth D x, w⟫_ℝ = mass x := by
    rw [active_pair D hG x x]
    simp only [signs_pair, mass]
  have hweak : (1 - L * theta D F) * mass x ≤ ‖f‖ * ‖w‖ := by
    apply le_trans _ (real_inner_le_norm f w)
    have hoff : |⟪synth F y, w⟫_ℝ| ≤ L * mass x * theta D F :=
      (off_pair D F x y).trans (mul_le_mul_of_nonneg_right hxy.2 (theta_nonneg D F))
    dsimp only [f]
    rw [inner_add_left, hsign]
    linarith only [neg_le_of_abs_le hoff]
  have hs := (sq_le_sq₀ (mul_nonneg hθ'.le (mass_nonneg x))
    (mul_nonneg (norm_nonneg f) (norm_nonneg w))).mpr hweak
  apply (le_div_iff₀ (sq_pos_of_ne_zero hxy.1)).mpr
  calc
    _ = lambdaSq D * ((1 - L * theta D F) * mass x) ^ 2 := by ring
    _ ≤ lambdaSq D * (‖f‖ * ‖w‖) ^ 2 := mul_le_mul_of_nonneg_left hs (lambda_pos D hG).le
    _ = (lambdaSq D * ‖w‖ ^ 2) * ‖f‖ ^ 2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (dual_energy D hG x) (sq_nonneg _)

theorem prove_claim_1 : claim_1 := by
  intro I J V _ _ _ _ _ _ D F L hG hθ
  have hL : 0 < L := by
    have h := (theta_nonneg D F).trans_lt hθ
    rw [one_div] at h
    exact inv_pos.mp h
  obtain ⟨x, y, hxy, hval⟩ := (compatibility_min D F hL.le).1
  exact (pointwise_bound D F hL hG hθ x y hxy).trans_eq hval

end Audit.A11380
