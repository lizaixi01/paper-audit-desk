import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Matrix.IsDiag
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Order.Compact

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10728

open Matrix
open scoped ComplexOrder



variable {M G : ℕ} {r K : Fin G → ℕ}

abbrev Beams (M : ℕ) (r : Fin G → ℕ) :=
  (g : Fin G) → Matrix (Fin M) (Fin (r g)) ℂ

abbrev Reduced (r K : Fin G → ℕ) :=
  (g : Fin G) → Matrix (Fin (r g)) (Fin (K g)) ℂ

abbrev Cov (K : Fin G → ℕ) :=
  (g : Fin G) → Matrix (Fin (K g)) (Fin (K g)) ℂ

-- The blocks of the Gram matrix of the concatenation [U₁, ..., U_G].
def TallUnitary (U : Beams M r) : Prop :=
  (∑ g, r g) ≤ M ∧
  (∀ g, (U g)ᴴ * U g = 1) ∧
  (∀ g h, g ≠ h → (U g)ᴴ * U h = 0)

-- The diagonal MAC covariances share a single sum-power budget.
def feasible (K : Fin G → ℕ) (P : ℝ) : Set (Cov K) :=
  {S | (∀ g, (S g).IsDiag ∧ (S g).PosSemidef) ∧ (∑ g, (S g).trace.re) ≤ P}

-- [REPAIR] For a fixed channel let A_g stand for Λ_g^(1/2) W_g, allowing every complex realization because the proof uses no distributional or rank hypothesis. The paper's square 𝔄_g is block A S g below.
noncomputable def block (A : Reduced r K) (S : Cov K) (g : Fin G) : Matrix (Fin (r g)) (Fin (r g)) ℂ :=
  A g * S g * (A g)ᴴ

noncomputable def fullDet (U : Beams M r) (A : Reduced r K) (S : Cov K) : ℂ :=
  (1 + ∑ g, U g * block A S g * (U g)ᴴ).det

noncomputable def groupDet (A : Reduced r K) (S : Cov K) (g : Fin G) : ℂ :=
  (1 + block A S g).det

-- [REPAIR] We use the paper's fixed-channel MAC–BC dual capacity formulas (sum-full-csi and sum-full-csi1), taking natural logs of positive real determinants. The maxima are written as suprema and proved attained below.
noncomputable def fullRate (U : Beams M r) (A : Reduced r K) (S : Cov K) : ℝ :=
  Real.log (fullDet U A S).re

noncomputable def pgpRate (A : Reduced r K) (S : Cov K) : ℝ :=
  ∑ g, Real.log (groupDet A S g).re

noncomputable def fullCapacity (U : Beams M r) (A : Reduced r K) (P : ℝ) : ℝ :=
  sSup (fullRate U A '' feasible K P)

noncomputable def pgpCapacity (A : Reduced r K) (P : ℝ) : ℝ :=
  sSup (pgpRate A '' feasible K P)

-- For eigen-beamforming B_g = U_g and physical channels H_h = U_h A_h,
-- B_gᴴ H_h vanishes off the diagonal and equals A_g on the diagonal.
theorem decouple {U : Beams M r} (hU : TallUnitary U) (A : Reduced r K) :
    (∀ g, (U g)ᴴ * (U g * A g) = A g) ∧
    (∀ g h, g ≠ h → (U g)ᴴ * (U h * A h) = 0) := by
  constructor
  · intro g
    rw [← Matrix.mul_assoc, hU.2.1 g, Matrix.one_mul]
  · intro g h hgh
    rw [← Matrix.mul_assoc, hU.2.2 g h hgh, Matrix.zero_mul]

theorem group_pos {P : ℝ} {S : Cov K} (hS : S ∈ feasible K P)
    (A : Reduced r K) (g : Fin G) : 0 < groupDet A S g := by
  have hb : (block A S g).PosSemidef := (hS.1 g).2.mul_mul_conjTranspose_same (A g)
  exact (Matrix.PosDef.one.add_posSemidef hb).det_pos

theorem full_pos {P : ℝ} {S : Cov K} (hS : S ∈ feasible K P)
    (U : Beams M r) (A : Reduced r K) : 0 < fullDet U A S := by
  unfold fullDet
  apply Matrix.PosDef.det_pos
  apply Matrix.PosDef.one.add_posSemidef
  apply Matrix.posSemidef_sum
  intro g _
  exact ((hS.1 g).2.mul_mul_conjTranspose_same (A g)).mul_mul_conjTranspose_same (U g)

-- [REPAIR] Even zero input powers are feasible, so the paper's square signal blocks can be singular. Orthogonality gives exact factorization without inverting those blocks, covering every feasible covariance.
theorem det_factor (B : Fin G → Matrix (Fin M) (Fin M) ℂ)
    (hB : ∀ g h, g ≠ h → B g * B h = 0) (s : Finset (Fin G)) :
    (1 + ∑ g ∈ s, B g).det = ∏ g ∈ s, (1 + B g).det := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hz : B i * (∑ j ∈ s, B j) = 0 := by
      rw [Matrix.mul_sum]
      exact Finset.sum_eq_zero fun j hj => hB i j (fun hij => hi (hij ▸ hj))
    have hf : 1 + (B i + ∑ j ∈ s, B j) = (1 + B i) * (1 + ∑ j ∈ s, B j) := by
      rw [Matrix.add_mul, Matrix.one_mul, Matrix.mul_add, Matrix.mul_one, hz, add_zero,
        add_comm (B i) (∑ j ∈ s, B j), ← add_assoc]
    rw [Finset.sum_insert hi, Finset.prod_insert hi, hf, Matrix.det_mul, ih]

theorem det_identity {U : Beams M r} (hU : TallUnitary U) (A : Reduced r K) (S : Cov K) :
    fullDet U A S = ∏ g, groupDet A S g := by
  let B := fun g => U g * block A S g * (U g)ᴴ
  have hB : ∀ i j, i ≠ j → B i * B j = 0 := by
    intro i j hij
    dsimp only [B]
    simp only [← Matrix.mul_assoc]
    rw [Matrix.mul_assoc _ (U i)ᴴ (U j), hU.2.2 i j hij, Matrix.mul_zero,
      Matrix.zero_mul, Matrix.zero_mul]
  refine (det_factor B hB Finset.univ).trans ?_
  refine Finset.prod_congr rfl ?_
  intro g _
  dsimp only [B, groupDet]
  rw [Matrix.det_one_add_mul_comm, ← Matrix.mul_assoc, hU.2.1 g, Matrix.one_mul]

lemma cast_re_of_pos {z : ℂ} (hz : 0 < z) : (z.re : ℂ) = z :=
  Complex.ext rfl (Complex.pos_iff.mp hz).2

theorem rates_equal {U : Beams M r} (hU : TallUnitary U) (A : Reduced r K)
    {P : ℝ} {S : Cov K} (hS : S ∈ feasible K P) :
    fullRate U A S = pgpRate A S := by
  have hreal : (fullDet U A S).re = ∏ g, (groupDet A S g).re := by
    apply Complex.ofReal_injective
    rw [cast_re_of_pos (full_pos hS U A), det_identity hU, Complex.ofReal_prod]
    exact Finset.prod_congr rfl fun g _ => (cast_re_of_pos (group_pos hS A g)).symm
  unfold fullRate pgpRate
  rw [hreal, Real.log_prod]
  exact fun g _ => (Complex.pos_iff.mp (group_pos hS A g)).1.ne'


abbrev Powers (K : Fin G → ℕ) := (g : Fin G) → Fin (K g) → ℝ

def budget (K : Fin G → ℕ) (P : ℝ) : Set (Powers K) :=
  {p | 0 ≤ p ∧ (∑ g, ∑ i, p g i) ≤ P}

noncomputable def toCov (p : Powers K) : Cov K :=
  fun g => Matrix.diagonal (fun i => (p g i : ℂ))

theorem feasible_image (K : Fin G → ℕ) (P : ℝ) :
    feasible K P = toCov '' budget K P := by
  ext S
  constructor
  · intro hS
    let p : Powers K := fun g i => (S g i i).re
    have hz (g : Fin G) (i : Fin (K g)) : 0 ≤ S g i i := (hS.1 g).2.diag_nonneg
    refine ⟨p, ⟨fun g i => (Complex.nonneg_iff.mp (hz g i)).1, ?_⟩, ?_⟩
    · simpa only [Matrix.trace, Complex.re_sum, Matrix.diag_apply, p] using hS.2
    · funext g
      refine Eq.trans ?_ (hS.1 g).1.diagonal_diag
      apply congrArg Matrix.diagonal
      funext i
      exact Complex.ext rfl (Complex.nonneg_iff.mp (hz g i)).2
  · rintro ⟨p, hp, rfl⟩
    constructor
    · intro g
      exact ⟨Matrix.isDiag_diagonal _, Matrix.PosSemidef.diagonal
        (fun i => Complex.zero_le_real.mpr (hp.1 g i))⟩
    · simpa only [toCov, Matrix.trace_diagonal, Complex.re_sum, Complex.ofReal_re] using hp.2

theorem budget_compact (K : Fin G → ℕ) (P : ℝ) : IsCompact (budget K P) := by
  have hc : Continuous (fun p : Powers K => ∑ g, ∑ i, p g i) :=
    continuous_finsetSum _ fun g _ => continuous_finsetSum _ fun i _ =>
      (continuous_apply i).comp (continuous_apply g)
  have hb : IsClosed (budget K P) :=
    (isClosed_le continuous_const continuous_id).inter (isClosed_le hc continuous_const)
  refine (isCompact_Icc (a := (0 : Powers K)) (b := fun _ _ => P)).of_isClosed_subset hb ?_
  intro p hp
  refine ⟨hp.1, ?_⟩
  intro g i
  have hg : p g i ≤ ∑ j, p g j :=
    Finset.single_le_sum (f := p g) (fun j _ => hp.1 g j) (Finset.mem_univ i)
  have ht : (∑ j, p g j) ≤ ∑ h, ∑ j, p h j :=
    Finset.single_le_sum (f := fun h => ∑ j, p h j)
      (fun h _ => Finset.sum_nonneg fun j _ => hp.1 h j) (Finset.mem_univ g)
  exact hg.trans (ht.trans hp.2)

theorem feasible_compact (K : Fin G → ℕ) (P : ℝ) : IsCompact (feasible K P) := by
  rw [feasible_image]
  apply (budget_compact K P).image
  apply continuous_pi
  intro g
  have h : Continuous (fun p : Powers K => fun i : Fin (K g) => (p g i : ℂ)) :=
    continuous_pi fun i => Complex.continuous_ofReal.comp
      ((continuous_apply i).comp (continuous_apply g))
  exact h.matrix_diagonal

theorem feasible_nonempty (K : Fin G → ℕ) {P : ℝ} (hP : 0 ≤ P) :
    (feasible K P).Nonempty := by
  rw [feasible_image]
  exact Set.Nonempty.image _ ⟨0, le_rfl, by simpa using hP⟩

theorem full_continuous (U : Beams M r) (A : Reduced r K) (P : ℝ) :
    ContinuousOn (fullRate U A) (feasible K P) := by
  have hc : Continuous (fun S : Cov K => ∑ g, U g * block A S g * (U g)ᴴ) := by
    refine continuous_finsetSum _ ?_
    intro g _
    have hb : Continuous (fun S : Cov K => block A S g) :=
      (continuous_const.matrix_mul (continuous_apply g)).matrix_mul continuous_const
    exact (continuous_const.matrix_mul hb).matrix_mul continuous_const
  have hd : Continuous (fullDet U A) := (continuous_const.add hc).matrix_det
  exact (Complex.continuous_re.comp hd).continuousOn.log fun S hS =>
    (Complex.pos_iff.mp (full_pos hS U A)).1.ne'

theorem peak {X : Type} {f : X → ℝ} {D : Set X} {x : X}
    (hx : x ∈ D) (hm : IsMaxOn f D x) : sSup (f '' D) = f x := by
  have he : IsGreatest (f '' D) (f x) := by
    refine ⟨⟨x, hx, rfl⟩, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    exact isMaxOn_iff.mp hm y hy
  exact he.csSup_eq






-- [REPAIR] The physical sum-power budget is nonnegative, including P = 0. This makes the feasible set nonempty. We include exact block decoupling and a common maximizing allocation to witness the claimed achievement of capacity.
def claim_1 : Prop :=
  ∀ (M G : ℕ) (r K : Fin G → ℕ) (U : Beams M r) (A : Reduced r K) (P : ℝ),
    0 ≤ P → TallUnitary U →
      (∀ g, (U g)ᴴ * (U g * A g) = A g) ∧
      (∀ g h, g ≠ h → (U g)ᴴ * (U h * A h) = 0) ∧
      fullCapacity U A P = pgpCapacity A P ∧
      ∃ S ∈ feasible K P, IsMaxOn (fullRate U A) (feasible K P) S ∧
        IsMaxOn (pgpRate A) (feasible K P) S

theorem prove_claim_1 : claim_1 := by
  intro M G r K U A P hP hU
  obtain ⟨hdiag, hoff⟩ := decouple hU A
  obtain ⟨S, hS, hm⟩ := (feasible_compact K P).exists_isMaxOn
    (feasible_nonempty K hP) (full_continuous U A P)
  have hp : IsMaxOn (pgpRate A) (feasible K P) S := by
    refine isMaxOn_iff.mpr ?_
    intro T hT
    rw [← rates_equal hU A hT, ← rates_equal hU A hS]
    exact isMaxOn_iff.mp hm T hT
  refine ⟨hdiag, hoff, ?_, S, hS, hm, hp⟩
  unfold fullCapacity pgpCapacity
  rw [peak hS hm, peak hS hp, rates_equal hU A hS]

end Audit.A10728
