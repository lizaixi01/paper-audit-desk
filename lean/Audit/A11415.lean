import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic.Linarith
import Mathlib.Data.Matrix.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Convex.Function
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Normed.Module.FiniteDimension

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A11415

open Matrix

abbrev Vec (n : ℕ) := Fin n → ℝ
abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

noncomputable def quad {n : ℕ} (Q : Mat n) (z : Vec n) : ℝ :=
  z ⬝ᵥ (Q *ᵥ z)

noncomputable def reg {n : ℕ} (Q : Mat n) (x y : Vec n) : ℝ :=
  quad Q (y - x) / 2

noncomputable def valF {n : ℕ} (Q : ℕ → Mat n) (x g : ℕ → Vec n) (t : ℕ) (y : Vec n) : ℝ :=
  ∑ i ∈ Finset.range t, (reg (Q i) (x i) y + g i ⬝ᵥ y)

lemma completeSquare {n : ℕ} {Q : Mat n} (hQ : Q.PosDef) (d g : Vec n) :
    0 ≤ quad Q d / 4 + g ⬝ᵥ d + quad Q⁻¹ g := by
  let x := Q⁻¹ *ᵥ g
  have hx : Q *ᵥ x = g := by
    dsimp only [x]
    rw [mulVec_mulVec, mul_nonsing_inv _ ((isUnit_iff_isUnit_det Q).mp hQ.isUnit), one_mulVec]
  have hsym : Qᵀ = Q := by
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact hQ.isHermitian
  have hcross : x ⬝ᵥ (Q *ᵥ d) = g ⬝ᵥ d := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hsym, hx]
  have h := hQ.posSemidef.dotProduct_mulVec_nonneg (d + x + x)
  rw [star_trivial] at h
  simp only [mulVec_add, hx, add_dotProduct, dotProduct_add, hcross,
    dotProduct_comm d g, dotProduct_comm x g] at h
  change 0 ≤ (d ⬝ᵥ (Q *ᵥ d)) / 4 + g ⬝ᵥ d + g ⬝ᵥ x
  linarith only [h]

lemma prefixPD {n : ℕ} (Q : ℕ → Mat n) (h0 : (Q 0).PosDef) (t : ℕ)
    (hq : ∀ i, i < t + 1 → (Q i).PosSemidef) :
    (∑ i ∈ Finset.range (t + 1), Q i).PosDef := by
  rw [Finset.sum_range_succ', add_comm]
  apply h0.add_posSemidef
  exact posSemidef_sum _ fun i hi => hq (i + 1) (Nat.succ_lt_succ (Finset.mem_range.mp hi))

lemma midIdent {n : ℕ} (Q : ℕ → Mat n) (x g : ℕ → Vec n) (t : ℕ) (a b : Vec n) :
    2 * valF Q x g t ((1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b) =
      valF Q x g t a + valF Q x g t b - quad (∑ i ∈ Finset.range t, Q i) (b - a) / 4 := by
  unfold valF quad
  rw [Finset.mul_sum, sum_mulVec, dotProduct_sum, Finset.sum_div,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl ?_
  intro i _
  simp only [reg, quad, mulVec_sub, mulVec_add, mulVec_smul, sub_dotProduct,
    add_dotProduct, smul_dotProduct, dotProduct_sub, dotProduct_add, dotProduct_smul,
    smul_eq_mul]
  ring

lemma valF_succ {n : ℕ} (Q : ℕ → Mat n) (x g : ℕ → Vec n) (t : ℕ) (y : Vec n) :
    valF Q x g (t+1) y =
      valF Q x g t y + (reg (Q t) (x t) y + g t ⬝ᵥ y) :=
  by unfold valF; rw [Finset.sum_range_succ]

lemma reg_nonneg {n : ℕ} {Q : Mat n} (hQ : Q.PosSemidef) (a b : Vec n) :
    0 ≤ reg Q a b := by
  unfold reg
  refine div_nonneg ?_ (by norm_num)
  simpa only [quad, star_trivial] using hQ.dotProduct_mulVec_nonneg (b - a)

/-- Compare the previous minimizer with the midpoint. The new penalty is centered
    at the previous minimizer, so its value there is zero. -/
lemma ftprlStep {n : ℕ} (Q : ℕ → Mat n) (x g : ℕ → Vec n) (t : ℕ)
    {F : Set (Vec n)} (hF : Convex ℝ F) (hx : x t ∈ F) (hy : x (t+1) ∈ F)
    (hmin : ∀ y ∈ F, valF Q x g t (x t) ≤ valF Q x g t y)
    (hq : (Q t).PosSemidef) (hpd : (∑ i ∈ Finset.range (t+1), Q i).PosDef) :
    valF Q x g t (x t) + g t ⬝ᵥ x t ≤
      valF Q x g (t+1) (x (t+1)) + quad (∑ i ∈ Finset.range (t+1), Q i)⁻¹ (g t) := by
  let m := (1 / 2 : ℝ) • x t + (1 / 2 : ℝ) • x (t+1)
  have hm : m ∈ F := hF hx hy (by norm_num : (0 : ℝ) ≤ 1/2)
    (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num)
  have hdot : g t ⬝ᵥ m = (1/2 : ℝ) * (g t ⬝ᵥ x t) + (1/2 : ℝ) * (g t ⬝ᵥ x (t+1)) := by
    simp only [m, dotProduct_add, dotProduct_smul, smul_eq_mul]
  have hreg : reg (Q t) (x t) (x t) = 0 := by simp [reg, quad]
  have hmid := midIdent Q x g (t+1) (x t) (x (t+1))
  change 2 * valF Q x g (t+1) m = _ at hmid
  rw [valF_succ Q x g t m, valF_succ Q x g t (x t), hreg, hdot] at hmid
  have hs := completeSquare hpd (x (t+1) - x t) (g t)
  rw [dotProduct_sub] at hs
  linarith only [hmin m hm, reg_nonneg hq (x t) m, hmid, hs]

/-- Exactly the linearized cumulative minimizations in Eq. (linearquadopt). -/
def ftprlRun {n : ℕ} (T : ℕ) (F : Set (Vec n)) (Q : ℕ → Mat n) (x g : ℕ → Vec n) : Prop :=
  x 0 = 0 ∧ ∀ t < T, x (t+1) ∈ F ∧
    ∀ y ∈ F, valF Q x g (t+1) (x (t+1)) ≤ valF Q x g (t+1) y

/-- The supporting affine lower bound on the feasible domain. -/
def subgradAt {n : ℕ} (F : Set (Vec n)) (f : Vec n → ℝ) (a g : Vec n) : Prop :=
  ∀ y ∈ F, f a + g ⬝ᵥ (y - a) ≤ f y

lemma ftprlQuadBound {n T : ℕ} {F : Set (Vec n)} {Q : ℕ → Mat n}
    {x g : ℕ → Vec n} {f : ℕ → Vec n → ℝ}
    (hF : Convex ℝ F) (hzero : 0 ∈ F) (h0 : (Q 0).PosDef)
    (hq : ∀ i < T, (Q i).PosSemidef) (hrun : ftprlRun T F Q x g)
    (hsub : ∀ i < T, subgradAt F (f i) (x i) (g i)) (u : Vec n) (hu : u ∈ F) :
    (∑ i ∈ Finset.range T, f i (x i)) - (∑ i ∈ Finset.range T, f i u) ≤
      (∑ i ∈ Finset.range T, reg (Q i) (x i) u) +
      ∑ i ∈ Finset.range T, quad (∑ j ∈ Finset.range (i+1), Q j)⁻¹ (g i) := by
  have opt : ∀ t ≤ T, x t ∈ F ∧ ∀ y ∈ F, valF Q x g t (x t) ≤ valF Q x g t y := by
    intro t ht
    cases t with
    | zero => exact ⟨by rw [hrun.1]; exact hzero, by simp [valF]⟩
    | succ t => exact hrun.2 t ht
  have acc : ∀ t ≤ T, (∑ i ∈ Finset.range t, f i (x i)) - (∑ i ∈ Finset.range t, f i u) ≤
      valF Q x g t (x t) - (∑ i ∈ Finset.range t, g i ⬝ᵥ u) +
      ∑ i ∈ Finset.range t, quad (∑ j ∈ Finset.range (i+1), Q j)⁻¹ (g i) := by
    intro t
    induction t with
    | zero => intro _; simp [valF]
    | succ t ih =>
      intro ht
      have hle : t ≤ T := Nat.le_of_lt ht
      have hpd := prefixPD Q h0 t (fun i hi => hq i (Nat.lt_of_lt_of_le hi ht))
      have step := ftprlStep Q x g t hF (opt t hle).1 (opt (t+1) ht).1
        (opt t hle).2 (hq t ht) hpd
      have hs := hsub t ht u hu
      rw [dotProduct_sub] at hs
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ]
      linarith only [ih hle, step, hs]
  have last := (opt T le_rfl).2 u hu
  have expand : valF Q x g T u =
      (∑ i ∈ Finset.range T, reg (Q i) (x i) u) +
      ∑ i ∈ Finset.range T, g i ⬝ᵥ u := Finset.sum_add_distrib
  rw [expand] at last
  linarith only [acc T le_rfl, last]

open scoped MatrixOrder

/-- Squared Euclidean norm after applying the positive semidefinite square root. -/
noncomputable def rootSq {n : ℕ} (Q : Mat n) (z : Vec n) : ℝ :=
  ‖(WithLp.toLp 2 (CFC.sqrt Q *ᵥ z) : EuclideanSpace ℝ (Fin n))‖ ^ 2

/-- Squared Euclidean norm after applying the inverse square root. -/
noncomputable def invRootSq {n : ℕ} (Q : Mat n) (z : Vec n) : ℝ :=
  ‖(WithLp.toLp 2 ((CFC.sqrt Q)⁻¹ *ᵥ z) : EuclideanSpace ℝ (Fin n))‖ ^ 2

lemma rootSq_eq {n : ℕ} {Q : Mat n} (hQ : Q.PosSemidef) (z : Vec n) :
    rootSq Q z = quad Q z := by
  have hs := (CFC.sqrt_nonneg Q).posSemidef.isHermitian.isSymm.eq
  unfold rootSq quad
  rw [EuclideanSpace.real_norm_sq_eq]
  simp only [pow_two]
  change (CFC.sqrt Q *ᵥ z) ⬝ᵥ (CFC.sqrt Q *ᵥ z) = _
  calc
    _ = z ⬝ᵥ ((CFC.sqrt Q)ᵀ *ᵥ (CFC.sqrt Q *ᵥ z)) :=
      (dotProduct_transpose_mulVec (CFC.sqrt Q) z (CFC.sqrt Q *ᵥ z)).symm
    _ = _ := by rw [hs, mulVec_mulVec, CFC.sqrt_mul_sqrt_self Q hQ.nonneg]

lemma invRootSq_eq {n : ℕ} {Q : Mat n} (hQ : Q.PosDef) (z : Vec n) :
    invRootSq Q z = quad Q⁻¹ z := by
  unfold invRootSq
  rw [hQ.posSemidef.inv_sqrt]
  exact rootSq_eq hQ.inv.posSemidef z

-- [REPAIR] SAFE_GENERALIZATION: L339–348 and L369–381. The supporting inequality suffices for every feasible comparator, including each hindsight minimizer, without requiring compactness.
theorem ftprlAnyComparator {n T : ℕ} {F : Set (Vec n)} {Q : ℕ → Mat n}
    {x g : ℕ → Vec n} {f : ℕ → Vec n → ℝ}
    (hF : Convex ℝ F) (hzero : 0 ∈ F) (h0 : (Q 0).PosDef)
    (hq : ∀ i, 0 < i → i < T → (Q i).PosSemidef)
    (hrun : ftprlRun T F Q x g)
    (hsub : ∀ i < T, subgradAt F (f i) (x i) (g i)) (u : Vec n) (hu : u ∈ F) :
    (∑ i ∈ Finset.range T, f i (x i)) - (∑ i ∈ Finset.range T, f i u) ≤
      (∑ i ∈ Finset.range T, rootSq (Q i) (u - x i) / 2) +
      ∑ i ∈ Finset.range T, invRootSq (∑ j ∈ Finset.range (i+1), Q j) (g i) := by
  have hps : ∀ i < T, (Q i).PosSemidef := by
    intro i hi
    cases i with
    | zero => exact h0.posSemidef
    | succ i => exact hq (i+1) (Nat.succ_pos _) hi
  refine (ftprlQuadBound hF hzero h0 hps hrun hsub u hu).trans_eq ?_
  apply congrArg₂ (· + ·)
  · refine Finset.sum_congr rfl ?_
    intro i hi
    rw [rootSq_eq (hps i (Finset.mem_range.mp hi))]
    rfl
  · refine Finset.sum_congr rfl ?_
    intro i hi
    have hiT : i + 1 ≤ T := Finset.mem_range.mp hi
    exact (invRootSq_eq (prefixPD Q h0 i (fun j hj => hps j (Nat.lt_of_lt_of_le hj hiT)))
      (g i)).symm

-- Theorem 2 of arXiv 1002.4908v2. Array index i denotes round i+1.
-- [REPAIR] IMPLICIT_GUARD: L54–59 and L370–381 presuppose a first round and Q₁, hence positive T. The bound holds for each actual hindsight minimizer without asserting attainment.
def claim_1 : Prop :=
  ∀ (n T : ℕ) (F : Set (Vec n)) (Q : ℕ → Mat n) (x g : ℕ → Vec n)
    (f : ℕ → Vec n → ℝ),
    0 < T → IsClosed F → Bornology.IsBounded F → Convex ℝ F → 0 ∈ F →
    (Q 0).PosDef → (∀ i, 0 < i → i < T → (Q i).PosSemidef) →
    (∀ i < T, ConvexOn ℝ F (f i)) →
    (∀ i < T, subgradAt F (f i) (x i) (g i)) →
    ftprlRun T F Q x g →
    ∀ u ∈ F, (∀ y ∈ F, (∑ i ∈ Finset.range T, f i u) ≤ ∑ i ∈ Finset.range T, f i y) →
      (∑ i ∈ Finset.range T, f i (x i)) - (∑ i ∈ Finset.range T, f i u) ≤
        (∑ i ∈ Finset.range T, rootSq (Q i) (u - x i) / 2) +
        ∑ i ∈ Finset.range T, invRootSq (∑ j ∈ Finset.range (i+1), Q j) (g i)

theorem prove_claim_1 : claim_1 := by
  intro n T F Q x g f _ _ _ hF hzero h0 hq _ hsub hrun u hu _
  exact ftprlAnyComparator hF hzero h0 hq hrun hsub u hu

open Matrix

abbrev OCV (n : ℕ) := Fin n → ℝ
abbrev OCM (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

variable {n T : ℕ}

-- Theorem 5, paper.tex 1006–1023. All rounds are indexed from zero.
-- On coordinates the arbitrary norm is x ↦ ‖e x‖. Every norm on ℝⁿ
-- occurs by taking E to be those coordinates with the chosen norm
-- and e the identity linear equivalence. No Euclidean norm is imposed.
def ocCosts (F : Set (OCV n)) (g : Fin T → OCV n) (J : Finset (Fin T)) : Set ℝ :=
  (fun u => ∑ t ∈ J, g t ⬝ᵥ u) '' F

noncomputable def ocRegret (F : Set (OCV n)) (g x : Fin T → OCV n) (J : Finset (Fin T)) : ℝ :=
  (∑ t ∈ J, g t ⬝ᵥ x t) - sInf (ocCosts F g J)

-- [REPAIR] TYPO_FIX L1050,L1007-L1013. Drop the stray subscript p and use the same arbitrary norm on both sides, as in L1026-L1030.
-- The symmetric-domain objective is exactly eq:fixedQF (618–621).
def ocQuad (F : Set (OCV n)) (Q : OCM n) : Set ℝ :=
  (fun u => 2 * (u ⬝ᵥ (Q *ᵥ u))) '' F

noncomputable def ocObjective (F : Set (OCV n)) (g : Fin T → OCV n) (Q : OCM n) : ℝ :=
  sSup (ocQuad F Q) + ∑ t, g t ⬝ᵥ (Q⁻¹ *ᵥ g t)

noncomputable def ocBounds (F : Set (OCV n)) (g : Fin T → OCV n) : Set ℝ :=
  ocObjective F g '' {Q | Q.PosDef}

-- The inner extrema are attained. The outer optimization is an infimum.
def ocExtrema (F : Set (OCV n)) (g : Fin T → OCV n) : Prop :=
  (∀ J, IsLeast (ocCosts F g J) (sInf (ocCosts F g J))) ∧
  (∀ Q, IsGreatest (ocQuad F Q) (sSup (ocQuad F Q))) ∧
  (ocBounds F g).Nonempty ∧ 0 ∈ lowerBounds (ocBounds F g) ∧
  IsGLB (ocBounds F g) (sInf (ocBounds F g))

-- [REPAIR] SAFE_GENERALIZATION L622-L633,L1007-L1013. No sign assumption on the first gradient or nonempty horizon is needed for either equality.
-- [REPAIR] SAFE_GENERALIZATION L1015-L1021,L1037-L1043. Include every feasible trajectory and round subset, hence all subgradient-only plays and every initial segment.
-- [REPAIR] SAFE_GENERALIZATION L618-L621,L1020-L1021,L1044-L1047. Prove inner extrema, boundedness below, and equality of both objective ranges as well as the required infima.
def claim_2 : Prop :=
  ∀ (n T : ℕ) (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : OCV n ≃ₗ[ℝ] E) (A : OCM n), A.PosDef → ∀ (g : Fin T → OCV n),
    let U := {u : OCV n | ‖e u‖ ≤ 1}
    let F := {v : OCV n | ‖e (A *ᵥ v)‖ ≤ 1}
    let ĝ := fun t => A⁻¹ *ᵥ g t
    ocExtrema F g ∧ ocExtrema U ĝ ∧
    (∀ J, ocCosts F g J = ocCosts U ĝ J ∧
      sInf (ocCosts F g J) = sInf (ocCosts U ĝ J)) ∧
    (∀ y : Fin T → OCV n, (∀ t, y t ∈ U) →
      let x := fun t => A⁻¹ *ᵥ y t
      (∀ t, x t ∈ F) ∧ (∀ t, g t ⬝ᵥ x t = ĝ t ⬝ᵥ y t) ∧
      (∀ J : Finset (Fin T), (∑ t ∈ J, g t ⬝ᵥ x t) = ∑ t ∈ J, ĝ t ⬝ᵥ y t) ∧
      (∀ J, ocRegret F g x J = ocRegret U ĝ y J)) ∧
    ocBounds F g = ocBounds U ĝ ∧ sInf (ocBounds F g) = sInf (ocBounds U ĝ)

theorem ocCompact {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : OCV n ≃ₗ[ℝ] E) : IsCompact {u : OCV n | ‖e u‖ ≤ 1} := by
  have : FiniteDimensional ℝ E := e.finiteDimensional
  have he : {u : OCV n | ‖e u‖ ≤ 1} = e.symm '' Metric.closedBall 0 1 := by
    ext u
    constructor
    · intro hu
      exact ⟨e u, by simpa only [Set.mem_ofPred_eq, Metric.mem_closedBall, dist_zero_right] using hu,
        e.symm_apply_apply u⟩
    · rintro ⟨w, hw, rfl⟩
      change ‖e (e.symm w)‖ ≤ 1
      rw [e.apply_symm_apply]
      simpa only [Metric.mem_closedBall, dist_zero_right] using hw
  rw [he]
  exact (isCompact_closedBall (0 : E) 1).image
    e.symm.toLinearMap.continuous_of_finiteDimensional

theorem ocAttained {F : Set (OCV n)} (hF : IsCompact F) (h0 : 0 ∈ F)
    (g : Fin T → OCV n) : ocExtrema F g := by
  have hne : F.Nonempty := ⟨0, h0⟩
  have hm (J : Finset (Fin T)) : IsLeast (ocCosts F g J) (sInf (ocCosts F g J)) := by
    have hc : Continuous (fun u : OCV n => ∑ t ∈ J, g t ⬝ᵥ u) :=
      continuous_finsetSum _ fun _ _ => continuous_const.dotProduct continuous_id
    exact (hF.image hc).isLeast_sInf (hne.image _)
  have hq (Q : OCM n) : IsGreatest (ocQuad F Q) (sSup (ocQuad F Q)) := by
    have hc : Continuous (fun u : OCV n => 2 * (u ⬝ᵥ (Q *ᵥ u))) :=
      continuous_const.mul (continuous_id.dotProduct (continuous_const.matrix_mulVec continuous_id))
    exact (hF.image hc).isGreatest_sSup (hne.image _)
  have hb : (ocBounds F g).Nonempty :=
    ⟨_, (1 : OCM n), Matrix.PosDef.one, rfl⟩
  have hl : 0 ∈ lowerBounds (ocBounds F g) := by
    rintro _ ⟨Q, hQ, rfl⟩
    change Q.PosDef at hQ
    refine add_nonneg ((hq Q).2 ⟨0, h0, by simp⟩) (Finset.sum_nonneg fun t _ => ?_)
    simpa using hQ.inv.posSemidef.dotProduct_mulVec_nonneg (g t)
  exact ⟨hm, hq, hb, hl, isGLB_csInf hb ⟨0, hl⟩⟩

theorem ocMove {A : OCM n} (hA : A.PosDef) (u v : OCV n) :
    u ⬝ᵥ (A *ᵥ v) = (A *ᵥ u) ⬝ᵥ v := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hA.isHermitian.isSymm.eq]

theorem ocCongr {A : OCM n} (hA : A.PosDef) (Q : OCM n) (u : OCV n) :
    (A *ᵥ u) ⬝ᵥ (Q *ᵥ (A *ᵥ u)) = u ⬝ᵥ ((A * Q * A) *ᵥ u) := by
  rw [← ocMove hA, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]

theorem ocPos {A Q : OCM n} (hA : A.PosDef) (hQ : Q.PosDef) :
    (A * Q * A).PosDef := by
  simpa only [hA.isHermitian.eq] using hQ.conjTranspose_mul_mul_same hA.mulVec_injective

theorem ocInverse {A : OCM n} (hA : A.PosDef) (u : OCV n) :
    A *ᵥ (A⁻¹ *ᵥ u) = u := by
  rw [Matrix.mulVec_mulVec, A.mul_nonsing_inv (A.isUnit_iff_isUnit_det.mp hA.isUnit),
    Matrix.one_mulVec]

theorem ocPull {A : OCM n} (hA : A.PosDef) (U : Set (OCV n)) :
    {v | A *ᵥ v ∈ U} = (A⁻¹).mulVec '' U := by
  ext v
  constructor
  · intro hv
    refine ⟨A *ᵥ v, hv, ?_⟩
    rw [Matrix.mulVec_mulVec, A.nonsing_inv_mul (A.isUnit_iff_isUnit_det.mp hA.isUnit),
      Matrix.one_mulVec]
  · rintro ⟨u, hu, rfl⟩
    change A *ᵥ (A⁻¹ *ᵥ u) ∈ U
    rwa [ocInverse hA]

theorem ocPenalty {A : OCM n} (hA : A.PosDef) (Q : OCM n) (v : OCV n) :
    v ⬝ᵥ (Q⁻¹ *ᵥ v) =
      (A⁻¹ *ᵥ v) ⬝ᵥ ((A⁻¹ * Q * A⁻¹)⁻¹ *ᵥ (A⁻¹ *ᵥ v)) := by
  rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev,
    A.nonsing_inv_nonsing_inv (A.isUnit_iff_isUnit_det.mp hA.isUnit),
    ← Matrix.mul_assoc, ← ocCongr hA, ocInverse hA]

theorem ocFixed {A : OCM n} (hA : A.PosDef) {F U : Set (OCV n)}
    (hp : F = (A⁻¹).mulVec '' U) (g : Fin T → OCV n) (Q : OCM n) :
    ocObjective F g Q = ocObjective U (fun t => A⁻¹ *ᵥ g t) (A⁻¹ * Q * A⁻¹) := by
  have hq : ocQuad F Q = ocQuad U (A⁻¹ * Q * A⁻¹) := by
    unfold ocQuad
    rw [hp, Set.image_image]
    exact Set.image_congr fun u _ => congrArg (2 * ·) (ocCongr hA.inv Q u)
  unfold ocObjective
  rw [hq]
  exact congrArg (_ + ·) (Finset.sum_congr rfl fun i _ => ocPenalty hA Q (g i))

-- Both directions are needed. Send Q to A⁻¹ Q A⁻¹, and R back to A R A.
theorem ocAllBounds {A : OCM n} (hA : A.PosDef) {F U : Set (OCV n)}
    (hp : F = (A⁻¹).mulVec '' U) (g : Fin T → OCV n) :
    ocBounds F g = ocBounds U (fun t => A⁻¹ *ᵥ g t) := by
  have hd := A.isUnit_iff_isUnit_det.mp hA.isUnit
  ext b
  constructor
  · rintro ⟨Q, hQ, rfl⟩
    exact ⟨A⁻¹ * Q * A⁻¹, ocPos hA.inv hQ, (ocFixed hA hp g Q).symm⟩
  · rintro ⟨R, hR, rfl⟩
    refine ⟨A * R * A, ocPos hA hR, ?_⟩
    rw [ocFixed hA hp, Matrix.mul_assoc A R A, A.nonsing_inv_mul_cancel_left _ hd,
      A.mul_nonsing_inv_cancel_right _ hd]

theorem prove_claim_2 : claim_2 := by
  intro n T E _ _ e A hA g
  let U := {u : OCV n | ‖e u‖ ≤ 1}
  let F := {v : OCV n | ‖e (A *ᵥ v)‖ ≤ 1}
  let ĝ := fun t => A⁻¹ *ᵥ g t
  have hp : F = (A⁻¹).mulVec '' U := ocPull hA U
  have hu : IsCompact U := ocCompact e
  have hf : IsCompact F := by
    rw [hp]
    exact hu.image (continuous_const.matrix_mulVec continuous_id)
  have hc (J : Finset (Fin T)) : ocCosts F g J = ocCosts U ĝ J := by
    unfold ocCosts
    rw [hp, Set.image_image]
    exact Set.image_congr fun u _ => Finset.sum_congr rfl fun i _ => ocMove hA.inv (g i) u
  have hb : ocBounds F g = ocBounds U ĝ := ocAllBounds hA hp g
  refine ⟨ocAttained hf (by simp [F]) g, ocAttained hu (by simp [U]) ĝ,
    fun J => ⟨hc J, congrArg sInf (hc J)⟩, ?_, hb, congrArg sInf hb⟩
  intro y hy
  let x := fun t => A⁻¹ *ᵥ y t
  have hx (t : Fin T) : x t ∈ F := by
    rw [hp]
    exact ⟨y t, hy t, rfl⟩
  have hl (t : Fin T) : g t ⬝ᵥ x t = ĝ t ⬝ᵥ y t := ocMove hA.inv (g t) (y t)
  have hs (J : Finset (Fin T)) :
      (∑ t ∈ J, g t ⬝ᵥ x t) = ∑ t ∈ J, ĝ t ⬝ᵥ y t :=
    Finset.sum_congr rfl fun t _ => hl t
  exact ⟨hx, hl, hs, fun J => congrArg₂ (· - ·) (hs J) (congrArg sInf (hc J))⟩

end Audit.A11415
