import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Abel
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.LinearAlgebra.Trace
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Topology.Algebra.Star.Unitary
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Prod

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10219

open Finset

open Matrix
open scoped Matrix.Norms.L2Operator

abbrev RMat (m n : ℕ) := Matrix (Fin m) (Fin n) ℝ
abbrev Edges (m n : ℕ) := Finset (Fin m × Fin n)
variable {m n r k : ℕ}

def agrees (S : Edges m n) (X Y : RMat m n) : Prop :=
  ∀ i j, (i,j) ∈ S → X i j = Y i j

def supported (S : Edges m n) (X : RMat m n) : Prop :=
  ∀ i j, (i,j) ∉ S → X i j = 0

def mask (S : Edges m n) (X : RMat m n) : RMat m n :=
  Matrix.of fun i j => if (i,j) ∈ S then X i j else 0

def pairing (X Y : RMat m n) : ℝ := ∑ i, ∑ j, X i j * Y i j
def energy (X : RMat m n) : ℝ := pairing X X
noncomputable def frob (X : RMat m n) : ℝ := Real.sqrt (energy X)
noncomputable def maxAbs (X : RMat m n) : ℝ := sSup {a | ∃ i j, a = |X i j|}
def rowE (U : RMat m r) (i : Fin m) : ℝ := ∑ a, (U i a) ^ 2
noncomputable def rowSize (U : RMat m r) : ℝ := Real.sqrt (sSup (Set.range (rowE U)))
def frame (U : RMat m r) : Prop := Uᵀ * U = 1
def proj (U : RMat m r) : RMat m m := U * Uᵀ
def tangentProj (U : RMat m r) (V : RMat n r) (X : RMat m n) : RMat m n :=
  proj U * X + X * proj V - proj U * X * proj V
def perpProj (U : RMat m r) (V : RMat n r) (X : RMat m n) : RMat m n :=
  X - tangentProj U V X
def tangent (U : RMat m r) (V : RMat n r) (X : RMat m n) : Prop :=
  ∃ (B : RMat r n) (A : RMat m r), X = U * B + A * Vᵀ
def aZero (U : RMat m r) (V : RMat n r) (u : ℝ) : Prop :=
  (∀ i, rowE U i ≤ u * r / m) ∧ (∀ j, rowE V j ≤ u * r / n)
def aOne (U : RMat m r) (V : RMat n r) (v : ℝ) : Prop :=
  ∀ i j, |(U * Vᵀ) i j| ≤ v * Real.sqrt ((r:ℝ) / (m * (n:ℝ)))
def singularExpansion (U : RMat m r) (V : RMat n r) (s : Fin r → ℝ) : RMat m n :=
  U * diagonal s * Vᵀ
def thinSVD (X : RMat m n) (U : RMat m r) (V : RMat n r) (s : Fin r → ℝ) : Prop :=
  frame U ∧ frame V ∧ (∀ i, 0 ≤ s i) ∧ X = singularExpansion U V s
noncomputable def nuc (X : RMat m n) : ℝ :=
  sSup {a | ∃ W : RMat m n, ‖W‖ ≤ 1 ∧ a = pairing W X}
def recovered (S : Edges m n) (X : RMat m n) : Prop :=
  ∀ Y : RMat m n, agrees S Y X → nuc Y ≤ nuc X → Y = X
def rankRecovered (S : Edges m n) (X : RMat m n) : Prop :=
  ∀ Y : RMat m n, agrees S Y X → Y.rank ≤ X.rank → Y = X

lemma realTransNorm (A : RMat m n) : ‖Aᵀ‖ = ‖A‖ := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.l2_opNorm_conjTranspose A

lemma gramNorm (A : RMat m n) : ‖Aᵀ * A‖ = ‖A‖ * ‖A‖ := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.l2_opNorm_conjTranspose_mul_self A

lemma idNorm (a : ℕ) (ha : 0 < a) : ‖(1 : RMat a a)‖ = 1 := by
  haveI : Nonempty (Fin a) := ⟨⟨0,ha⟩⟩
  change ‖diagonal (1 : Fin a → ℝ)‖ = 1
  rw [Matrix.l2_opNorm_diagonal, norm_one]

lemma frameNorm {U : RMat m r} (h : frame U) (hr : 0 < r) : ‖U‖ = 1 := by
  have s := gramNorm U
  rw [show Uᵀ * U = 1 from h, idNorm _ hr] at s
  nlinarith [norm_nonneg U]

def columnBasis (i : Fin m) : RMat m 1 := Matrix.of fun k _ => if k = i then 1 else 0

lemma colFrame (i : Fin m) : frame (columnBasis i) := by
  unfold frame
  ext j k
  simp [Matrix.mul_apply, columnBasis, Matrix.one_apply, Subsingleton.elim j k]

lemma opEntryLe (A : RMat m n) (i : Fin m) (j : Fin n) : |A i j| ≤ ‖A‖ := by
  have hx : (columnBasis i)ᵀ * A * columnBasis j = (A i j) • (1 : RMat 1 1) := by
    ext a b
    simp [Matrix.mul_apply, columnBasis, Matrix.one_apply, Subsingleton.elim a b]
  have h := (Matrix.l2_opNorm_mul ((columnBasis i)ᵀ * A) (columnBasis j)).trans
    (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))
  rw [hx, norm_smul, Real.norm_eq_abs, idNorm 1 (by decide), realTransNorm,
    frameNorm (colFrame i) (by decide), frameNorm (colFrame j) (by decide)] at h
  simpa using h

lemma proj_sym (U : RMat m r) : (proj U)ᵀ = proj U := by simp [proj]

lemma proj_sq {U : RMat m r} (hu : frame U) : proj U * proj U = proj U := by
  unfold proj
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ, show Uᵀ * U = 1 from hu, Matrix.one_mul]

lemma proj_le {U : RMat m r} (hu : frame U) : ‖proj U‖ ≤ 1 := by
  have q := gramNorm (proj U)
  rw [proj_sym, proj_sq hu] at q
  nlinarith

lemma compl_le {U : RMat m r} (hu : frame U) : ‖1 - proj U‖ ≤ 1 := by
  have q := gramNorm (1 - proj U)
  rw [transpose_sub, transpose_one, proj_sym, sub_mul, mul_sub (proj U), proj_sq hu,
    one_mul, mul_one, sub_self, sub_zero] at q
  nlinarith

lemma rowDiag (U : RMat m r) (i : Fin m) : (proj U) i i = rowE U i := by
  simp [proj, rowE, Matrix.mul_apply, pow_two]

lemma rowNonneg (U : RMat m r) (i : Fin m) : 0 ≤ rowE U i :=
  Finset.sum_nonneg fun a _ => sq_nonneg _

lemma rowLeOne {U : RMat m r} (hu : frame U) (i : Fin m) : rowE U i ≤ 1 := by
  rw [← rowDiag]
  exact (le_abs_self _).trans ((opEntryLe _ _ _).trans (proj_le hu))

lemma frameDiag {U : RMat m r} (hu : frame U) (a : Fin r) : ∑ i, (U i a)^2 = 1 := by
  have h : (Uᵀ * U) a a = (1 : RMat r r) a a := by rw [show Uᵀ * U = 1 from hu]
  simpa [Matrix.mul_apply, sq] using h

lemma frameEnergy {U : RMat m r} (hu : frame U) : ∑ i, rowE U i = (r : ℝ) := by
  unfold rowE
  rw [Finset.sum_comm]
  simp [frameDiag hu]

lemma perpId (U : RMat m r) (V : RMat n r) (X : RMat m n) :
    perpProj U V X = (1 - proj U) * X * (1 - proj V) := by
  unfold perpProj tangentProj
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul]
  abel

lemma perpBound {U : RMat m r} {V : RMat n r} (hu : frame U) (hv : frame V) (X : RMat m n) :
    ‖perpProj U V X‖ ≤ ‖X‖ := by
  rw [perpId]
  calc
    _ ≤ ‖(1 - proj U) * X‖ * ‖1 - proj V‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ (‖1 - proj U‖ * ‖X‖) * 1 := by gcongr; exact Matrix.l2_opNorm_mul _ _; exact compl_le hv
    _ ≤ (1 * ‖X‖) * 1 := by gcongr; exact compl_le hu
    _ = ‖X‖ := by ring

lemma pairingTrace (W X : RMat m n) : pairing W X = Matrix.trace (Wᵀ * X) := by
  unfold pairing
  rw [Finset.sum_comm]
  simp [Matrix.trace,Matrix.mul_apply]

lemma pairingSwap (W X : RMat m n) : pairing W X = pairing X W := by
  simp [pairing, mul_comm]

lemma pairAdd (W X Y : RMat m n) : pairing W (X + Y) = pairing W X + pairing W Y := by
  simp [pairing,mul_add,Finset.sum_add_distrib]

lemma pairSub (W X Y : RMat m n) : pairing W (X - Y) = pairing W X - pairing W Y := by
  simp [pairing,mul_sub,Finset.sum_sub_distrib]

lemma pairSmul (W X : RMat m n) (a : ℝ) : pairing W (a • X) = a * pairing W X := by
  simp [pairing,Finset.mul_sum, mul_left_comm]

lemma energyPositive {X : RMat m n} (hx : X ≠ 0) : 0 < energy X := by
  obtain ⟨i,j,hij⟩ : ∃ i j, X i j ≠ 0 := by
    by_contra! h
    exact hx (Matrix.ext fun i j => h i j)
  unfold energy pairing
  refine Finset.sum_pos' (fun i _ => Finset.sum_nonneg fun j _ => mul_self_nonneg _) ?_
  exact ⟨i,Finset.mem_univ _,Finset.sum_pos' (fun j _ => mul_self_nonneg _)
    ⟨j,Finset.mem_univ _,mul_self_pos.mpr hij⟩⟩

lemma pairingFeasible (W X : RMat m n) (hw : ‖W‖ ≤ 1) :
    pairing W X ≤ nuc X := by
  refine le_csSup ?_ ⟨W,hw,rfl⟩
  refine ⟨∑ i, ∑ j, |X i j|,?_⟩
  rintro _ ⟨A,hA,rfl⟩
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  have h := (opEntryLe A i j).trans hA
  exact (le_abs_self _).trans (by rw [abs_mul]; simpa using mul_le_mul_of_nonneg_right h (abs_nonneg (X i j)))

lemma nucUpper (X : RMat m n) (a : ℝ) (h : ∀ W : RMat m n, ‖W‖ ≤ 1 → pairing W X ≤ a) :
    nuc X ≤ a := by
  refine csSup_le ⟨_,0,by simp,rfl⟩ ?_
  rintro _ ⟨W,hw,rfl⟩
  exact h W hw

lemma normUV {U : RMat m r} {V : RMat n r} (hu : frame U) (hv : frame V)
    (hr : 0 < r) : ‖U * Vᵀ‖ ≤ 1 := by
  simpa [frameNorm hu hr, frameNorm hv hr, realTransNorm] using (Matrix.l2_opNorm_mul U Vᵀ)

lemma svdPair (U : RMat m r) (V : RMat n r) (s : Fin r → ℝ) (W : RMat m n) :
    pairing W (singularExpansion U V s) = ∑ i, (Uᵀ * W * V) i i * s i := by
  rw [pairingSwap,pairingTrace]
  unfold singularExpansion
  rw [Matrix.transpose_mul,Matrix.transpose_transpose,Matrix.transpose_mul,Matrix.diagonal_transpose,
    Matrix.mul_assoc, Matrix.mul_assoc, Matrix.trace_mul_comm V,
    Matrix.mul_assoc]
  simp [Matrix.trace,mul_comm]

lemma pairUV {U : RMat m r} {V : RMat n r} (hu : frame U) (hv : frame V) (s : Fin r → ℝ) :
    pairing (U * Vᵀ) (singularExpansion U V s) = ∑ i, s i := by
  rw [svdPair, ← Matrix.mul_assoc Uᵀ,show Uᵀ * U = 1 from hu,Matrix.one_mul,
    show Vᵀ * V = 1 from hv]
  simp

lemma svdNuc {U : RMat m r} {V : RMat n r} {s : Fin r → ℝ} {X : RMat m n}
    (hr : 0 < r) (hs : thinSVD X U V s) : nuc X = ∑ i, s i := by
  obtain ⟨hu,hv,hp,rfl⟩ := hs
  refine le_antisymm (nucUpper _ _ ?_) ?_
  · intro W hw
    have h : ‖Uᵀ * W * V‖ ≤ 1 := by
      calc
        _ ≤ ‖Uᵀ * W‖ * ‖V‖ := Matrix.l2_opNorm_mul _ _
        _ ≤ ‖Uᵀ‖ * ‖W‖ * ‖V‖ :=
          mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
        _ ≤ 1 := by simpa [realTransNorm,frameNorm hu hr,frameNorm hv hr] using hw
    rw [svdPair]
    refine Finset.sum_le_sum (fun i _ => ?_)
    have ht := (le_abs_self _).trans ((opEntryLe _ i i).trans h)
    simpa using mul_le_mul_of_nonneg_right ht (hp i)
  · rw [← pairUV hu hv s]
    exact pairingFeasible _ _ (normUV hu hv hr)

def claim_35 : Prop :=
  ∀ (m n : ℕ) (X Y : RMat m n) (t : ℝ), 0 ≤ t → t ≤ 1 →
    nuc (t • X + (1-t) • Y) ≤ t * nuc X + (1-t) * nuc Y

theorem prove_claim_35 : claim_35 := by
  intro m n X Y t h0 h1
  refine nucUpper _ _ (fun W hw => ?_)
  rw [pairAdd,pairSmul,pairSmul]
  exact add_le_add (mul_le_mul_of_nonneg_left (pairingFeasible W X hw) h0)
    (mul_le_mul_of_nonneg_left (pairingFeasible W Y hw) (sub_nonneg.mpr h1))

lemma pairingContinuous (X : RMat m n) : Continuous (fun W : RMat m n => pairing W X) := by
  unfold pairing
  exact continuous_finsetSum _ (fun i _ => continuous_finsetSum _ fun j _ =>
    (((continuous_id : Continuous (fun W : RMat m n => W)).matrix_elem i j).mul continuous_const))

lemma attainedNuc (X : RMat m n) :
    ∃ W : RMat m n, ‖W‖ ≤ 1 ∧ pairing W X = nuc X := by
  have hc : IsCompact {W : RMat m n | ‖W‖ ≤ 1} := by
    simpa [Metric.closedBall,dist_zero_right] using isCompact_closedBall (0 : RMat m n) (1:ℝ)
  obtain ⟨W,hw,hm⟩ := hc.exists_isMaxOn ⟨0,by simp⟩ (pairingContinuous X).continuousOn
  exact ⟨W,hw,le_antisymm (pairingFeasible W X hw) (nucUpper _ _ fun A ha => hm ha)⟩

lemma nucDual (W H : RMat m n) : pairing W H ≤ ‖W‖ * nuc H := by
  by_cases hw : W = 0
  · simp [hw,pairing]
  have hp := norm_pos_iff.mpr hw
  have ha : ‖‖W‖⁻¹ • W‖ ≤ 1 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),inv_mul_cancel₀ hp.ne']
  have hz := pairingFeasible _ H ha
  rw [pairingSwap,pairSmul,pairingSwap,inv_mul_le_iff₀ hp] at hz
  exact hz

lemma positiveNuc {X : RMat m n} (hx : X ≠ 0) : 0 < nuc X := by
  have hb := (show 0 < pairing X X from energyPositive hx).trans_le (nucDual X X)
  exact pos_of_mul_pos_right hb (norm_nonneg _)

def claim_7 : Prop :=
  ∀ (m n : ℕ), 0 < m → 0 < n →
    (∀ W H : RMat m n, pairing W H ≤ ‖W‖ * nuc H) ∧
    (∀ H : RMat m n, ∃ W : RMat m n, ‖W‖ = 1 ∧ pairing W H = ‖W‖ * nuc H)

theorem prove_claim_7 : claim_7 := by
  intro m n hm hn
  refine ⟨nucDual,fun H => ?_⟩
  obtain ⟨W,hw,he⟩ := attainedNuc H
  by_cases hz : H = 0
  · let A := columnBasis (⟨0,hm⟩ : Fin m) * (columnBasis (⟨0,hn⟩ : Fin n))ᵀ
    have hA : ‖A‖ = 1 := by
      apply le_antisymm (normUV (colFrame _) (colFrame _) (by decide))
      simpa [A,columnBasis,Matrix.mul_apply] using opEntryLe A ⟨0,hm⟩ ⟨0,hn⟩
    refine ⟨A,hA,?_⟩
    rw [← he,hz,hA]
    simp [pairing]
  · have hle := nucDual W H
    rw [he] at hle
    have hw' : ‖W‖ = 1 := le_antisymm hw
      (le_of_mul_le_mul_right (by simpa using hle : 1 * nuc H ≤ ‖W‖ * nuc H) (positiveNuc hz))
    exact ⟨W,hw',by rw [he,hw',one_mul]⟩

lemma frameFix {U : RMat m r} (hu : frame U) : proj U * U = U := by
  unfold proj
  rw [Matrix.mul_assoc,show Uᵀ * U = 1 from hu,Matrix.mul_one]

lemma frameFixT {U : RMat m r} (hu : frame U) : Uᵀ * proj U = Uᵀ := by
  simpa only [Matrix.transpose_mul,proj_sym] using congrArg Matrix.transpose (frameFix hu)

lemma leftPerp {U : RMat m r} (hu : frame U) (V : RMat n r) (X : RMat m n) :
    Uᵀ * perpProj U V X = 0 := by
  rw [perpId,← Matrix.mul_assoc,← Matrix.mul_assoc, Matrix.mul_sub Uᵀ, Matrix.mul_one,
      frameFixT hu, sub_self,Matrix.zero_mul,Matrix.zero_mul]

lemma rightPerp {V : RMat n r} (hv : frame V) (U : RMat m r) (X : RMat m n) :
    perpProj U V X * V = 0 := by
  rw [perpId,Matrix.mul_assoc, Matrix.sub_mul 1 (proj V) V, Matrix.one_mul,frameFix hv,sub_self,Matrix.mul_zero]

lemma perpAdj (U : RMat m r) (V : RMat n r) (X Y : RMat m n) :
    pairing (perpProj U V X) Y = pairing X (perpProj U V Y) := by
  rw [perpId, perpId, pairingTrace, pairingTrace, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_sub, Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_one,
    proj_sym, proj_sym, Matrix.mul_assoc, Matrix.trace_mul_comm (1 - proj V)]
  simp only [Matrix.mul_assoc]

lemma perpFixed {U : RMat m r} {V : RMat n r} {W : RMat m n}
    (h₁ : Uᵀ * W = 0) (h₂ : W * V = 0) : perpProj U V W = W := by
  have e : proj U * W = 0 := by
    unfold proj; rw [Matrix.mul_assoc,h₁,Matrix.mul_zero]
  have f : W * proj V = 0 := by
    unfold proj; rw [← Matrix.mul_assoc,h₂,Matrix.zero_mul]
  simp [perpProj,tangentProj,e,f]

lemma tangentPerp {U : RMat m r} {V : RMat n r} (hu : frame U) (hv : frame V)
    (X : RMat m n) : tangent U V X ↔ perpProj U V X = 0 := by
  constructor
  · rintro ⟨B,A,rfl⟩
    have hf : (1 - proj U) * U = 0 := by
      rw [Matrix.sub_mul,Matrix.one_mul,frameFix hu,sub_self]
    have hg : Vᵀ * (1 - proj V) = 0 := by
      rw [Matrix.mul_sub,Matrix.mul_one,frameFixT hv,sub_self]
    rw [perpId,Matrix.mul_add, ← Matrix.mul_assoc (1-proj U) U,hf,
      Matrix.zero_mul,zero_add,Matrix.mul_assoc, Matrix.mul_assoc A,hg,Matrix.mul_zero,Matrix.mul_zero]
  · intro hx
    refine ⟨Uᵀ * X, (X - proj U * X) * V,?_⟩
    rw [← Matrix.mul_assoc U, Matrix.mul_assoc (X - proj U * X), Matrix.sub_mul]
    have h := sub_eq_zero.mp hx
    unfold tangentProj at h
    rw [← add_sub_assoc]
    exact h

lemma orthContractions (A B : RMat n n)
    (ha : Aᵀ = A) (hb : Bᵀ = B) (ha1 : ‖A‖ ≤ 1) (hb1 : ‖B‖ ≤ 1)
    (hab : A * B = 0) : ‖A+B‖ ≤ 1 := by
  by_contra! h
  let d := ‖A+B‖ - 1
  have hd : 0 < d := sub_pos.mpr h
  have hn : ∀ k : ℕ, ∃ X Y : RMat n n, Xᵀ = X ∧ Yᵀ = Y ∧ ‖X‖ ≤ 1 ∧ ‖Y‖ ≤ 1 ∧ X * Y = 0 ∧
      1 + (k+1 : ℝ) * d ≤ ‖X+Y‖ := by
    intro k
    induction k with
    | zero =>
      exact ⟨A,B,ha,hb,ha1,hb1,hab,by dsimp [d]; norm_num⟩
    | succ k ih =>
      obtain ⟨X,Y,hx,hy,hx1,hy1,hxy,hk⟩ := ih
      have hyx : Y * X = 0 := by
        simpa only [Matrix.transpose_mul,hx,hy,Matrix.transpose_zero] using congrArg Matrix.transpose hxy
      refine ⟨X * X,Y * Y,by rw [Matrix.transpose_mul,hx],by rw [Matrix.transpose_mul,hy],
        (Matrix.l2_opNorm_mul X X).trans (by nlinarith [norm_nonneg X]),
        (Matrix.l2_opNorm_mul Y Y).trans (by nlinarith [norm_nonneg Y]),?_,?_⟩
      · rw [Matrix.mul_assoc,← Matrix.mul_assoc X Y,hxy,Matrix.zero_mul,Matrix.mul_zero]
      · have he := gramNorm (X+Y)
        rw [Matrix.transpose_add,hx,hy,Matrix.add_mul,Matrix.mul_add,Matrix.mul_add,
          hxy,hyx,add_zero,zero_add] at he
        rw [he,Nat.cast_succ]
        nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) hd.le, sq_nonneg (‖X+Y‖-1)]
  obtain ⟨k,hk⟩ := exists_nat_gt (1/d)
  obtain ⟨X,Y,_,_,hx,hy,_,hxy⟩ := hn k
  linarith [norm_add_le X Y,(div_lt_iff₀ hd).mp hk]

lemma perpSummandNorm {U : RMat m r} {V : RMat n r} {Z : RMat m n}
    (hu : frame U) (hv : frame V) (hl : Uᵀ * Z = 0) (hr : Z * V = 0)
    (hz : ‖Z‖ ≤ 1) : ‖U * Vᵀ + Z‖ ≤ 1 := by
  have hc : (U * Vᵀ)ᵀ * Z = 0 := by
    rw [Matrix.transpose_mul,Matrix.mul_assoc,hl,Matrix.mul_zero]
  have hd : Zᵀ * (U * Vᵀ) = 0 := by
    simpa only [Matrix.transpose_mul,Matrix.transpose_transpose,Matrix.transpose_zero]
      using congrArg Matrix.transpose hc
  have hq : (U * Vᵀ + Z)ᵀ * (U * Vᵀ + Z) = proj V + Zᵀ * Z := by
    rw [Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,hc,hd,
      add_zero,zero_add,Matrix.transpose_mul,Matrix.transpose_transpose,
      ← Matrix.mul_assoc, Matrix.mul_assoc V, show Uᵀ * U = 1 from hu, Matrix.mul_one]
    rfl
  have hzv : Vᵀ * Zᵀ = 0 := by
    simpa only [Matrix.transpose_mul, Matrix.transpose_zero] using congrArg Matrix.transpose hr
  have h0 : proj V * (Zᵀ * Z) = 0 := by
    unfold proj; rw [Matrix.mul_assoc,← Matrix.mul_assoc Vᵀ,hzv,Matrix.zero_mul,Matrix.mul_zero]
  have ht : ‖U * Vᵀ + Z‖ * ‖U * Vᵀ + Z‖ ≤ 1 := by
    rw [← gramNorm,hq]
    exact orthContractions _ _ (proj_sym V) (by rw [Matrix.transpose_mul,Matrix.transpose_transpose])
      (proj_le hv) (by rw [gramNorm]; nlinarith [norm_nonneg Z]) h0
  nlinarith

def nucSubgrad (X W : RMat m n) : Prop :=
  ∀ Y, nuc X + pairing W (Y - X) ≤ nuc Y

lemma supportedPair {S : Edges m n} {W X Y : RMat m n} (h : supported S W) (e : agrees S Y X) :
    pairing W (Y-X) = 0 := by
  unfold pairing
  refine Finset.sum_eq_zero (fun i _ => Finset.sum_eq_zero fun j _ => ?_)
  by_cases q : (i,j) ∈ S
  · simp [e i j q]
  · simp [h i j q]

def claim_57 : Prop :=
  ∀ (m n : ℕ) (S : Edges m n) (M X W : RMat m n),
    agrees S X M → supported S W → nucSubgrad X W →
    ∀ Y, agrees S Y M → nuc X ≤ nuc Y

theorem prove_claim_57 : claim_57 := by
  intro m n S M X W hx hw hg Y hy
  have he : agrees S Y X := fun i j hij => (hy i j hij).trans (hx i j hij).symm
  simpa [supportedPair hw he] using hg Y

lemma faceSubgrad {U : RMat m r} {V : RMat n r} {s : Fin r → ℝ} {X W : RMat m n}
    (hr : 0 < r) (hs : thinSVD X U V s) (hl : Uᵀ * W = 0)
    (ho : W * V = 0) (hw : ‖W‖ ≤ 1) : nucSubgrad X (U * Vᵀ + W) := by
  have he := svdNuc hr hs
  obtain ⟨hu,hv,hp,rfl⟩ := hs
  intro Y
  have h : pairing W (singularExpansion U V s) = 0 := by
    rw [svdPair,hl,Matrix.zero_mul]
    simp
  rw [pairSub, pairingSwap _ (singularExpansion U V s), pairAdd,
    pairingSwap _ (U * Vᵀ),pairUV hu hv,pairingSwap _ W,h,he,add_zero,add_sub_cancel]
  exact pairingFeasible _ _ (perpSummandNorm hu hv hl ho hw)

lemma zeroPerpPair {U : RMat m r} {V : RMat n r} (hu : frame U) (hv : frame V)
    (X H : RMat m n) :
    pairing (perpProj U V X) H = pairing (perpProj U V X) (perpProj U V H) := by
  conv_lhs => rw [← perpFixed (leftPerp hu V X) (rightPerp hv U X)]
  exact perpAdj _ _ _ _

def claim_6 : Prop :=
  ∀ (m n r : ℕ) (U : RMat m r) (V : RMat n r) (s : Fin r → ℝ)
    (S : Edges m n) (M X : RMat m n), 0 < r → r ≤ m → r ≤ n →
    thinSVD X U V s → (∀ a, 0 < s a) → agrees S X M →
    (∃ Y, supported S Y ∧ tangentProj U V Y = U * Vᵀ ∧ ‖perpProj U V Y‖ < 1) →
    (∀ H, tangent U V H → agrees S H 0 → H = 0) → recovered S X

theorem prove_claim_6 : claim_6 := by
  rintro m n r U V s S M X hr hm hn hs hpos hf ⟨Y,hy,ht,hlt⟩ hinj A hA hnuc
  let H := A-X
  let T := perpProj U V H
  have hu := hs.1
  have hv := hs.2.1
  have h0 : agrees S H 0 := by
    intro i j hij
    simp [H,hA i j hij]
  obtain ⟨Z,hz,he⟩ := attainedNuc T
  have hg := faceSubgrad hr hs (leftPerp hu V Z) (rightPerp hv U Z) (perpBound hu hv Z |>.trans hz) A
  have hZY : pairing (perpProj U V Z) H = nuc T := (perpAdj _ _ _ _).trans he
  have hYY : pairing (perpProj U V Y) H ≤ ‖perpProj U V Y‖ * nuc T :=
    (zeroPerpPair hu hv Y H).trans_le (nucDual _ T)
  have heq : U * Vᵀ + perpProj U V Y = Y := by
    unfold perpProj
    rw [ht]; abel
  have horth : pairing (U * Vᵀ) H + pairing (perpProj U V Y) H = 0 := by
    rw [pairingSwap,pairingSwap (perpProj U V Y),← pairAdd,heq,pairingSwap]
    exact supportedPair hy hA
  change nuc X + pairing _ H ≤ nuc A at hg
  rw [pairingSwap _ H,pairAdd,pairingSwap H (U * Vᵀ),pairingSwap H (perpProj U V Z),hZY] at hg
  have hT : T = 0 := by
    by_contra hne
    have hbad := mul_lt_mul_of_pos_right hlt (positiveNuc hne)
    linarith
  exact sub_eq_zero.mp (hinj H ((tangentPerp hu hv H).mpr hT) h0)

def outer (x : Fin m → ℝ) (y : Fin n → ℝ) : RMat m n :=
  Matrix.of fun i j => x i * y j

def ambiguousOne (S : Edges m n) (x : Fin m → ℝ) (y : Fin n → ℝ) : Prop :=
  ∃ (z : Fin m → ℝ) (w : Fin n → ℝ), z ≠ 0 ∧ w ≠ 0 ∧
    agrees S (outer z w) (outer x y) ∧ outer z w ≠ outer x y

def tangentKernel (S : Edges m n) (x : Fin m → ℝ) (y : Fin n → ℝ) : Prop :=
  ∃ (a : Fin m → ℝ) (b : Fin n → ℝ), outer a y + outer x b ≠ 0 ∧
    agrees S (outer a y + outer x b) 0

def missed (S : Edges m n) : Prop :=
  (∃ i, ∀ j, (i,j) ∉ S) ∨ (∃ j, ∀ i, (i,j) ∉ S)

def cutExists (S : Edges m n) : Prop :=
  ∃ (f : Fin m → Bool) (g : Fin n → Bool),
    (∃ i j, f i ≠ g j) ∧ ∀ i j, (i,j) ∈ S → f i = g j

lemma witNZ {x : Fin m → ℝ} (h : x ≠ 0) : ∃ i, x i ≠ 0 := by
  by_contra! h'
  exact h (funext h')

lemma zeroRowAlt {S : Edges m n} {x : Fin m → ℝ} {y : Fin n → ℝ}
    (hy : y ≠ 0) (i : Fin m) (hi : ∀ j, (i,j) ∈ S → y j = 0) :
    ambiguousOne S x y ∧ tangentKernel S x y := by
  obtain ⟨j,hj⟩ := witNZ hy
  let u := if x i = 0 then (1:ℝ) else -x i
  have hu : u ≠ 0 ∧ u ≠ x i := by
    dsimp [u]
    split
    · constructor <;> intro ha <;> linarith
    · rename_i hn
      constructor <;> intro ha <;> apply hn <;> linarith
  let z := Function.update x i u
  constructor
  · refine ⟨z,y,fun h => hu.1 ?_,hy,?_,?_⟩
    · simpa [z] using congrFun h i
    · intro k l hkl
      by_cases he : k = i
      · subst k; simp [outer,hi l hkl]
      · simp [outer,z,he]
    · intro he
      apply hu.2
      apply mul_right_cancel₀ hj
      simpa [z,outer] using congrArg (fun A : RMat m n => A i j) he
  · refine ⟨(fun k => if k=i then 1 else 0),0,?_,?_⟩
    · intro he
      apply hj
      simpa [outer] using congrArg (fun A : RMat m n => A i j) he
    · intro k l hkl
      by_cases he : k = i
      · subst k; simp [outer, hi l hkl]
      · simp [outer,he]

lemma zeroColAlt {S : Edges m n} {x : Fin m → ℝ} {y : Fin n → ℝ}
    (hx : x ≠ 0) (j : Fin n) (hj : ∀ i, (i,j) ∈ S → x i = 0) :
    ambiguousOne S x y ∧ tangentKernel S x y := by
  obtain ⟨i,hi⟩ := witNZ hx
  let u := if y j = 0 then (1:ℝ) else -y j
  have hu : u ≠ 0 ∧ u ≠ y j := by
    dsimp [u]
    split
    · constructor <;> intro ha <;> linarith
    · rename_i hn
      constructor <;> intro ha <;> apply hn <;> linarith
  let w := Function.update y j u
  constructor
  · refine ⟨x,w,hx,fun h => hu.1 ?_,?_,?_⟩
    · simpa [w] using congrFun h j
    · intro k l hkl
      by_cases he : l = j
      · subst l; simp [outer,hj k hkl]
      · simp [outer,w,he]
    · intro he
      apply hu.2
      apply mul_left_cancel₀ hi
      simpa [w,outer] using congrArg (fun A : RMat m n => A i j) he
  · refine ⟨0,(fun l => if l=j then 1 else 0),?_,?_⟩
    · intro he
      apply hi
      simpa [outer] using congrArg (fun A : RMat m n => A i j) he
    · intro k l hkl
      by_cases he : l = j
      · subst l; simp [outer, hj k hkl]
      · simp [outer,he]

lemma cutObstructions {S : Edges m n} {x : Fin m → ℝ} {y : Fin n → ℝ}
    (hx : x ≠ 0) (hy : y ≠ 0) (hc : cutExists S) :
    ambiguousOne S x y ∧ tangentKernel S x y := by
  obtain ⟨f,g,⟨i,j,hij⟩,edge⟩ := hc
  by_cases hi : ∀ b, (i,b) ∈ S → y b = 0
  · exact zeroRowAlt hy i hi
  by_cases hj : ∀ a, (a,j) ∈ S → x a = 0
  · exact zeroColAlt hx j hj
  push Not at hi hj
  obtain ⟨a,ha,hxa⟩ := hj
  obtain ⟨b,hb,hyb⟩ := hi
  have hab : f a ≠ g b := by
    rw [edge a j ha, ← edge i b hb]
    exact Ne.symm hij
  let z := fun k => if f k then -x k else x k
  let w := fun l => if g l then -y l else y l
  have hxy := mul_ne_zero hxa hyb
  constructor
  · refine ⟨z,w,?_,?_,?_,?_⟩
    · intro h; have he := congrFun h a
      cases ha' : f a <;> simp [z,ha',hxa] at he
    · intro h; have he := congrFun h b
      cases hb' : g b <;> simp [w,hb',hyb] at he
    · intro k l hkl
      simp only [outer,Matrix.of_apply,z,w,edge k l hkl]
      cases g l <;> simp
    · intro h
      have he := congrArg (fun A : RMat m n => A a b) h
      cases ha' : f a <;> cases hb' : g b <;> simp [ha',hb',outer,z,w] at he hab
      all_goals apply hxy; linarith
  · refine ⟨z,-w,?_,?_⟩
    · intro h
      have he := congrArg (fun A : RMat m n => A a b) h
      cases ha' : f a <;> cases hb' : g b <;> simp [ha',hb',outer,z,w] at he hab
      all_goals exact he.elim hxa hyb
    · intro k l hkl
      simp only [outer, Matrix.add_apply, Matrix.of_apply, Matrix.zero_apply,Pi.neg_apply,z,w,edge k l hkl]
      cases g l <;> simp

lemma missedCut {S : Edges m n} (hm : 0 < m) (hn : 0 < n) (h : missed S) : cutExists S := by
  rcases h with ⟨i,hi⟩ | ⟨j,hj⟩
  · refine ⟨fun a => decide (a=i), fun _ => false, ⟨i,⟨0,hn⟩,by simp⟩,?_⟩
    intro a b hab
    have hne : a ≠ i := by rintro rfl; exact hi b hab
    simp [hne]
  · refine ⟨fun _ => false, fun b => decide (b=j), ⟨⟨0,hm⟩,j,by simp⟩,?_⟩
    intro a b hab
    have hne : b ≠ j := by rintro rfl; exact hj a hab
    simp [hne]

def claim_33 : Prop :=
  ∀ (n : ℕ) (S : Edges n n) (x y : Fin n → ℝ),
    0 < n → x ≠ 0 → y ≠ 0 → missed S → ambiguousOne S x y

theorem prove_claim_33 : claim_33 := by
  intro n S x y hn hx hy hm
  exact (cutObstructions hx hy (missedCut hn hn hm)).1

def claim_65 : Prop :=
  ∀ (n : ℕ) (S : Edges n n) (x y : Fin n → ℝ),
    0 < n → x ≠ 0 → y ≠ 0 → missed S → tangentKernel S x y

theorem prove_claim_65 : claim_65 := by
  intro n S x y hn hx hy hm
  exact (cutObstructions hx hy (missedCut hn hn hm)).2

def claim_66 : Prop :=
  ∀ (n : ℕ) (S : Edges n n) (x y : Fin n → ℝ),
    0 < n → x ≠ 0 → y ≠ 0 → cutExists S → ambiguousOne S x y

theorem prove_claim_66 : claim_66 := by
  intro n S x y hn hx hy hc
  exact (cutObstructions hx hy hc).1

def claim_67 : Prop :=
  ∀ (n : ℕ) (S : Edges n n) (x y : Fin n → ℝ),
    0 < n → x ≠ 0 → y ≠ 0 → cutExists S → tangentKernel S x y

theorem prove_claim_67 : claim_67 := by
  intro n S x y hn hx hy hc
  exact (cutObstructions hx hy hc).2

def claim_34 : Prop :=
  ∀ (m n : ℕ) (S : Edges m n) (M : RMat m n) (r : ℕ), M.rank ≤ r →
    (∀ Y, agrees S Y M → Y.rank ≤ r → Y = M) →
    (∀ Y, agrees S Y M → M.rank ≤ Y.rank) ∧ rankRecovered S M

theorem prove_claim_34 : claim_34 := by
  intro m n S M r hm h
  constructor
  · intro Y hY
    by_cases e : Y.rank ≤ r
    · rw [h Y hY e]
    · exact hm.trans (le_of_not_ge e)
  · exact fun Y hY hy => h Y hY (hy.trans hm)

def claim_38 : Prop :=
  ∀ (n : ℕ) (i : Fin n) (y : Fin n → ℝ), y ≠ 0 →
    let e : Fin n → ℝ := fun a => if a = i then 1 else 0
    (∀ b, outer e y i b = y b) ∧ (∀ a b, a ≠ i → outer e y a b = 0) ∧
    ∀ S : Edges n n, (∃ j, (i,j) ∉ S) → ambiguousOne S e y

theorem prove_claim_38 : claim_38 := by
  intro n i y hy e
  refine ⟨fun b => ?_,fun a b ha => ?_,?_⟩
  · simp [outer,e]
  · simp [outer,e,ha]
  · rintro S ⟨j,hj⟩
    have he : e ≠ 0 := by intro h; simpa [e] using congrFun h i
    refine (zeroColAlt he j ?_).1
    intro a ha
    have hne : a ≠ i := by rintro rfl; contradiction
    simp [e,hne]

def claim_44 : Prop :=
  ∀ (n d k : ℕ) (f : Fin n → Fin d → ℝ) (W : RMat d k) (y : RMat n k)
    (S : Edges n k), (∀ i j, (i,j) ∈ S → y i j = 1 ∨ y i j = -1) →
    ((∀ i j, (i,j) ∈ S → (∑ a, W a j * f i a) = y i j) ↔
      ∀ i j, (i,j) ∈ S →
        (∑ a, ∑ b, f i a * W a b * (if b = j then 1 else 0)) = y i j)

theorem prove_claim_44 : claim_44 := by
  intro n d k f W y S hy
  simp [mul_ite, mul_comm]

def unitEntry (i : Fin m) (j : Fin n) : RMat m n :=
  Matrix.of fun a b => if a = i ∧ b = j then 1 else 0

def claim_46 : Prop :=
  ∀ (n : ℕ) (M X : RMat n n) (S : Edges n n),
    (∀ i j, (i,j) ∈ S → pairing (unitEntry i j) X = pairing (unitEntry i j) M) ↔
      agrees S X M

lemma unitPicking (i : Fin m) (j : Fin n) (A : RMat m n) : pairing (unitEntry i j) A = A i j := by
  simp [pairing,unitEntry,ite_mul,ite_and]

theorem prove_claim_46 : claim_46 := by
  intro n M X S
  simp only [unitPicking,agrees]

def leverage (U : RMat m r) (V : RMat n r) (i : Fin m) (j : Fin n) : ℝ :=
  rowE U i + rowE V j - rowE U i * rowE V j

def weightedLeverage (U : RMat m r) (V : RMat n r) (X : RMat m n) : RMat m n :=
  Matrix.of fun i j => X i j * leverage U V i j

def claim_19 : Prop :=
  ∀ (n r : ℕ) (U V : RMat n r) (u : ℝ), 0 < r → r ≤ n → frame U → frame V →
    0 < u → aZero U V u → ∀ X : RMat n n,
    ‖weightedLeverage U V X‖ ≤ (2 * u * r / n) * ‖X‖

lemma diagRows {U : RMat m r} {c : ℝ} (hc : 0 ≤ c) (hu : ∀ i, rowE U i ≤ c) :
    ‖diagonal (rowE U)‖ ≤ c := by
  rw [Matrix.l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg hc]
  intro i
  rw [Real.norm_eq_abs, abs_of_nonneg (rowNonneg U i)]
  exact hu i

lemma diagResidual {U : RMat m r} (hu : frame U) :
    ‖1 - diagonal (rowE U)‖ ≤ 1 := by
  have he : 1 - diagonal (rowE U) = diagonal (fun i => 1 - rowE U i) := by
    ext i j
    by_cases h : i = j <;> simp [h, Matrix.diagonal_apply, Matrix.one_apply]
  rw [he, Matrix.l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  rw [Real.norm_eq_abs,abs_le]
  constructor <;> linarith [rowNonneg U i, rowLeOne hu i]

theorem prove_claim_19 : claim_19 := by
  intro n r U V u hr hn hu hv hp h X
  have h0 : 0 ≤ u * r / (n:ℝ) := by positivity
  have hU := diagRows h0 h.1
  have hV := diagRows h0 h.2
  have he : weightedLeverage U V X =
      diagonal (rowE U) * X * (1 - diagonal (rowE V)) + X * diagonal (rowE V) := by
    rw [mul_sub, mul_one]
    ext i j
    simp [weightedLeverage,leverage]
    ring
  rw [he]
  calc
    _ ≤ ‖diagonal (rowE U) * X * (1 - diagonal (rowE V))‖ + ‖X * diagonal (rowE V)‖ :=
          norm_add_le _ _
    _ ≤ ‖diagonal (rowE U) * X‖ * ‖1 - diagonal (rowE V)‖ +
          ‖X‖ * ‖diagonal (rowE V)‖ := add_le_add (Matrix.l2_opNorm_mul _ _) (Matrix.l2_opNorm_mul _ _)
    _ ≤ ‖diagonal (rowE U) * X‖ * 1 + ‖X‖ * (u * r / n) := by
          gcongr
          exact diagResidual hv
    _ ≤ (‖diagonal (rowE U)‖ * ‖X‖) * 1 + ‖X‖ * (u * r / n) := by
          gcongr; exact Matrix.l2_opNorm_mul _ _
    _ ≤ (u * r / n * ‖X‖) * 1 + ‖X‖ * (u * r / n) := by gcongr
    _ = _ := by ring

lemma tangentAdj (U : RMat m r) (V : RMat n r) (X Y : RMat m n) :
    pairing (tangentProj U V X) Y = pairing X (tangentProj U V Y) := by
  have h := perpAdj U V X Y
  unfold perpProj at h
  rw [pairingSwap _ Y,pairSub,pairingSwap Y X,pairingSwap Y (tangentProj U V X),pairSub] at h
  linarith

lemma tangentFixed {U : RMat m r} {V : RMat n r} (hu : frame U) (hv : frame V)
    {X : RMat m n} (hx : tangent U V X) : tangentProj U V X = X :=
  (sub_eq_zero.mp ((tangentPerp hu hv X).mp hx)).symm

lemma tangentMember {U : RMat m r} {V : RMat n r} (hu : frame U) (hv : frame V)
    (X : RMat m n) : tangent U V (tangentProj U V X) := by
  refine ⟨Uᵀ * X, (X - proj U * X) * V,?_⟩
  rw [← Matrix.mul_assoc U, Matrix.mul_assoc (X - proj U * X), Matrix.sub_mul, ← add_sub_assoc]
  rfl

def claim_59 : Prop :=
  ∀ (m n r : ℕ) (U : RMat m r) (V : RMat n r), frame U → frame V →
    ∀ X : RMat m n,
      tangent U V (tangentProj U V X) ∧
      (∀ Y, tangent U V Y → pairing (X-tangentProj U V X) Y = 0) ∧
      X - tangentProj U V X = (1-proj U) * X * (1-proj V)

theorem prove_claim_59 : claim_59 := by
  intro m n r U V hu hv X
  refine ⟨tangentMember hu hv X,?_,perpId U V X⟩
  intro Y hy
  change pairing (perpProj U V X) Y = 0
  rw [perpAdj,(tangentPerp hu hv Y).mp hy]
  simp [pairing]

lemma projEnergy {U : RMat m r} {V : RMat n r} (hu : frame U) (hv : frame V)
    (X : RMat m n) : energy (tangentProj U V X) = pairing X (tangentProj U V X) := by
  unfold energy
  rw [tangentAdj,tangentFixed hu hv (tangentMember hu hv X)]

lemma projUnit (U : RMat m r) (V : RMat n r) (i a : Fin m) (j b : Fin n) :
    tangentProj U V (unitEntry i j) a b =
      (proj U) a i * (if b = j then 1 else 0) + (proj V) b j * (if a = i then 1 else 0) -
      (proj U) a i * (proj V) b j := by
  have h : (proj V) j b = (proj V) b j :=
    congrArg (fun A : RMat n n => A b j) (proj_sym V)
  have h1 : ∀ c, (proj U * unitEntry i j) a c = if c = j then (proj U) a i else 0 := by
    intro c
    by_cases e : c = j <;> simp [Matrix.mul_apply,unitEntry,e]
  have h2 : (unitEntry i j * proj V) a b = if a=i then (proj V) j b else 0 := by
    by_cases e : a = i <;> simp [Matrix.mul_apply,unitEntry,e]
  have h3 : (proj U * unitEntry i j * proj V) a b = (proj U) a i * (proj V) j b := by
    rw [Matrix.mul_apply]
    simp [h1,ite_mul]
  simp only [tangentProj,Matrix.add_apply,Matrix.sub_apply,h1,h2,h3,h,mul_ite,mul_one,mul_zero]

lemma tangentUnitEnergy {U : RMat m r} {V : RMat n r} (hu : frame U) (hv : frame V)
    (i : Fin m) (j : Fin n) :
    energy (tangentProj U V (unitEntry i j)) = leverage U V i j := by
  rw [projEnergy hu hv, unitPicking, projUnit, rowDiag, rowDiag]
  simp [leverage]

lemma levBound {U : RMat m r} {V : RMat n r} {u : ℝ} (hr : 0 < r)
    (hm : r ≤ m) (hn : r ≤ n) (hu : 0 < u) (h : aZero U V u) (i : Fin m) (j : Fin n) :
    leverage U V i j ≤ 2 * u * r / (min m n : ℕ) := by
  have hp : 0 < ((min m n : ℕ):ℝ) := by exact_mod_cast lt_min (hr.trans_le hm) (hr.trans_le hn)
  have a := (h.1 i).trans (div_le_div_of_nonneg_left (by positivity) hp (by exact_mod_cast min_le_left m n))
  have b := (h.2 j).trans (div_le_div_of_nonneg_left (by positivity) hp (by exact_mod_cast min_le_right m n))
  unfold leverage
  rw [show 2 * u * r / ((min m n : ℕ):ℝ) = 2 * (u * r / (min m n : ℕ)) by ring]
  linarith [mul_nonneg (rowNonneg U i) (rowNonneg V j)]

def claim_63 : Prop :=
  ∀ (m n r : ℕ) (U : RMat m r) (V : RMat n r) (u : ℝ), 0 < r → r ≤ m → r ≤ n →
    frame U → frame V → 0 < u → aZero U V u → ∀ i j,
    tangentProj U V (unitEntry i j) = (proj U * columnBasis i) * (columnBasis j)ᵀ +
                                  columnBasis i * (proj V * columnBasis j)ᵀ -
                                  (proj U * columnBasis i) * (proj V * columnBasis j)ᵀ ∧
    energy (tangentProj U V (unitEntry i j)) = pairing (tangentProj U V (unitEntry i j)) (unitEntry i j) ∧
    energy (tangentProj U V (unitEntry i j)) = leverage U V i j ∧
    energy (tangentProj U V (unitEntry i j)) ≤ 2 * u * r / (min m n : ℕ)

theorem prove_claim_63 : claim_63 := by
  intro m n r U V u hr hm hn hu hv hp h i j
  have he := tangentUnitEnergy hu hv i j
  refine ⟨?_,(projEnergy hu hv _).trans (pairingSwap _ _),he,he.trans_le (levBound hr hm hn hp h i j)⟩
  have h0 : unitEntry i j = columnBasis i * (columnBasis j)ᵀ := by
    ext a b
    by_cases ha : a = i <;> simp [Matrix.mul_apply,unitEntry,columnBasis,ha]
  rw [h0,Matrix.transpose_mul,proj_sym]
  simp only [tangentProj,Matrix.mul_assoc]

def claim_69 : Prop :=
  ∀ (m n r : ℕ) (U : RMat m r) (V : RMat n r) (u : ℝ), 0 < r → r ≤ m → r ≤ n →
    frame U → frame V → 0 < u → aZero U V u → ∀ i j,
      let total := ∑ a, ∑ b, |tangentProj U V (unitEntry a b) i j| ^ 2
      total = energy (tangentProj U V (unitEntry i j)) ∧ total ≤ 2 * u * r / (min m n : ℕ)

theorem prove_claim_69 : claim_69 := by
  intro m n r U V u hr hm hn hu hv hp h i j total
  have hc : ∀ a b, tangentProj U V (unitEntry a b) i j = tangentProj U V (unitEntry i j) a b := by
    intro a b
    rw [← unitPicking i j (tangentProj U V (unitEntry a b)),← tangentAdj, pairingSwap,unitPicking]
  have he : total = energy (tangentProj U V (unitEntry i j)) := by
    simp only [total,hc,sq_abs]
    simp only [energy,pairing,sq]
  exact ⟨he,he.trans_le ((tangentUnitEnergy hu hv i j).trans_le (levBound hr hm hn hp h i j))⟩

lemma energyNonneg (X : RMat m n) : 0 ≤ energy X := by
  unfold energy pairing
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => mul_self_nonneg (X i j)

lemma dropPair {S : Edges m n} {W : RMat m n} (hw : supported S W) (X : RMat m n) :
    pairing W (mask S X) = pairing W X := by
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl fun j _ => ?_)
  by_cases h : (i,j) ∈ S <;> simp [mask,h]
  simp [hw i j h]

lemma maskSupported (S : Edges m n) (A : RMat m n) : supported S (mask S A) := by
  intro i j h
  simp [mask,h]

lemma maskAdj (S : Edges m n) (A B : RMat m n) :
    pairing (mask S A) B = pairing A (mask S B) := by
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl fun j _ => ?_)
  by_cases h : (i,j) ∈ S <;> simp [mask,h]

lemma maskIdem (S : Edges m n) (A : RMat m n) : mask S (mask S A) = mask S A := by
  ext i j
  by_cases h : (i,j) ∈ S <;> simp [mask,h]

lemma energyEq (X Y : RMat m n) (hp : pairing X Y = energy X) :
    energy Y = energy X + energy (Y-X) := by
  unfold energy at *
  rw [pairSub,pairingSwap (Y-X) Y,pairSub,pairingSwap (Y-X) X,pairSub,pairingSwap Y X,hp]
  ring

lemma energyUnique (X Y : RMat m n) (hp : pairing X Y = energy X) (hl : energy Y ≤ energy X) :
    Y = X := by
  by_contra h
  linarith [energyEq X Y hp,energyPositive (sub_ne_zero.mpr h)]

def certificateConstraint (S : Edges m n) (U : RMat m r) (V : RMat n r) (Y : RMat m n) : Prop :=
  tangentProj U V (mask S Y) = U * Vᵀ

def claim_60 : Prop :=
  ∀ (m n r : ℕ) (S : Edges m n) (U : RMat m r) (V : RMat n r),
    frame U → frame V → ∀ Y, certificateConstraint S U V Y →
      (∀ A, certificateConstraint S U V A → energy Y ≤ energy A) →
      supported S Y ∧ tangentProj U V Y = U * Vᵀ

theorem prove_claim_60 : claim_60 := by
  intro m n r S U V hu hv Y hy hmin
  have hx : certificateConstraint S U V (mask S Y) := by
    unfold certificateConstraint; rw [maskIdem]; exact hy
  have eq : Y = mask S Y := energyUnique _ _
    (dropPair (maskSupported S Y) Y).symm (hmin _ hx)
  exact ⟨eq.symm ▸ maskSupported S Y,by rw [eq];exact hy⟩

def claim_61 : Prop :=
  ∀ (m n r : ℕ) (S : Edges m n) (U : RMat m r) (V : RMat n r),
    frame U → frame V →
    (∀ B, tangent U V B → ∃! A, tangent U V A ∧
      tangentProj U V (mask S (tangentProj U V A)) = B) →
    ∃ F, tangent U V F ∧ tangentProj U V (mask S (tangentProj U V F)) = U * Vᵀ ∧
      let Y := mask S (tangentProj U V F)
      certificateConstraint S U V Y ∧
      ∀ Z, certificateConstraint S U V Z → energy Y ≤ energy Z ∧ (energy Z ≤ energy Y → Z = Y)

theorem prove_claim_61 : claim_61 := by
  intro m n r S U V hu hv hinv
  have ht : tangent U V (U * Vᵀ) := ⟨Vᵀ,0, by rw [Matrix.zero_mul,add_zero]⟩
  obtain ⟨F,⟨hf,hg⟩,_⟩ := hinv _ ht
  refine ⟨F,hf,hg,?_⟩
  let Y := mask S (tangentProj U V F)
  have hc : certificateConstraint S U V Y := by
    unfold certificateConstraint Y
    rw [maskIdem];exact hg
  refine ⟨hc,?_⟩
  intro Z hz
  have le : ∀ A, certificateConstraint S U V A → pairing Y A = pairing F (U * Vᵀ) := by
    intro A ha
    unfold Y
    rw [maskAdj,tangentAdj,show tangentProj U V (mask S A) = U * Vᵀ from ha]
  have he : pairing Y Z = energy Y := (le Z hz).trans (le Y hc).symm
  exact ⟨(energyEq Y Z he).symm ▸ le_add_of_nonneg_right (energyNonneg (Z-Y)),energyUnique Y Z he⟩

lemma pairRowCS (U : RMat m r) (V : RMat n r) (i : Fin m) (j : Fin n) :
    ((U * Vᵀ) i j) ^ 2 ≤ rowE U i * rowE V j := by
  simpa only [rowE,Matrix.mul_apply,Matrix.transpose_apply] using
    (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun l => U i l) (fun l => V j l))

def claim_40 : Prop :=
  ∀ (m n r : ℕ) (U : RMat m r) (V : RMat n r) (u : ℝ),
    0 < r → r ≤ m → r ≤ n → frame U → frame V → 0 < u → aZero U V u →
    aOne U V (u * Real.sqrt r)

theorem prove_claim_40 : claim_40 := by
  intro m n r U V u hr hm hn hu hv hp h i j
  have h1 : ((U * Vᵀ) i j)^2 ≤ (u * r / m) * (u * r / n) :=
    (pairRowCS U V i j).trans (mul_le_mul (h.1 i) (h.2 j) (rowNonneg V j) (by positivity))
  have h2 : (u * Real.sqrt r * Real.sqrt ((r:ℝ) / (m * (n:ℝ))))^2 =
      (u * r / m) * (u * r / n) := by
    rw [mul_pow, mul_pow,Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    ring
  exact le_of_sq_le_sq (by rw [sq_abs, h2]; exact h1) (by positivity)

def boundedEntries (U : RMat m r) (b : ℝ) : Prop :=
  ∀ i a, (U i a)^2 ≤ b / m

lemma boundedRow {U : RMat m r} {b : ℝ} (h : boundedEntries U b) (i : Fin m) :
    rowE U i ≤ b * r / m := by
  calc
    _ ≤ ∑ _a : Fin r, b / m := Finset.sum_le_sum (fun a _ => h i a)
    _ = _ := by simp; ring

def claim_42 : Prop :=
  ∀ (n r : ℕ) (U V : RMat n r) (b : ℝ),
    0 < r → r ≤ n → frame U → frame V → 0 < b →
    boundedEntries U b → boundedEntries V b → aZero U V b

theorem prove_claim_42 : claim_42 := by
  intro n r U V b _ _ _ _ _ hx hy
  exact ⟨boundedRow hx, boundedRow hy⟩

def claim_51 : Prop :=
  ∀ (n r : ℕ) (U V : RMat n r) (b : ℝ), 0 < r → r ≤ n → frame U → frame V →
    0 < b → boundedEntries U b → boundedEntries V b →
    ∀ i j, (∀ a, U i a = V j a) → (∀ a, |U i a| = Real.sqrt (b/n)) →
      maxAbs (U * Vᵀ) = b * r / n

lemma absRowBound {U : RMat m r} {V : RMat n r} {i : Fin m} {j : Fin n} {c : ℝ}
    (hc : 0 ≤ c) (hu : rowE U i ≤ c) (hv : rowE V j ≤ c) : |(U * Vᵀ) i j| ≤ c := by
  apply le_of_sq_le_sq _ hc
  rw [sq_abs,pow_two c]
  exact (pairRowCS U V i j).trans (mul_le_mul hu hv (rowNonneg V j) hc)

theorem prove_claim_51 : claim_51 := by
  intro n r U V b hr hn hu hv hb hx hy i j e f
  have h : (U * Vᵀ) i j = b * r / n := by
    rw [Matrix.mul_apply]
    calc
      _ = ∑ _a : Fin r, b / n := by
        apply Finset.sum_congr rfl
        intro a _
        rw [Matrix.transpose_apply, ← e a, ← pow_two, ← sq_abs, f a, Real.sq_sqrt (by positivity)]
      _ = _ := by simp; ring
  have hp : 0 ≤ b * r / (n:ℝ) := by positivity
  have hem : b * r / (n:ℝ) ∈ {a | ∃ i j, a = |(U * Vᵀ) i j|} :=
    ⟨i,j,by rw [h,abs_of_nonneg hp]⟩
  have hb' : ∀ a ∈ {a | ∃ i j, a = |(U * Vᵀ) i j|}, a ≤ b * r / (n:ℝ) := by
    rintro _ ⟨s,t,rfl⟩
    exact absRowBound hp (boundedRow hx s) (boundedRow hy t)
  exact le_antisymm (csSup_le ⟨_,hem⟩ hb') (le_csSup ⟨_,hb'⟩ hem)

def claim_70 : Prop :=
  ∀ (m n r : ℕ) (U : RMat m r) (V : RMat n r) (u : ℝ),
    0 < r → r ≤ m → r ≤ n → frame U → frame V → 0 < u → aZero U V u →
    (∀ i, (∑ j, |(U * Vᵀ) i j| ^ 2) ≤ u * r / (min m n : ℕ)) ∧
    (∀ j, (∑ i, |(U * Vᵀ) i j| ^ 2) ≤ u * r / (min m n : ℕ))

lemma leftEnergy {V : RMat n r} (hv : frame V) (U : RMat m r) (i : Fin m) :
    (∑ j, |(U * Vᵀ) i j|^2) = rowE U i := by
  have he : proj (U * Vᵀ) = proj U := by
    change (U * Vᵀ) * (U * Vᵀ)ᵀ = U * Uᵀ
    rw [Matrix.transpose_mul, Matrix.transpose_transpose, ← Matrix.mul_assoc,
      Matrix.mul_assoc U Vᵀ V, show Vᵀ * V = 1 from hv, Matrix.mul_one]
  simpa only [rowE,sq_abs] using (rowDiag (U * Vᵀ) i).symm.trans
    ((congrArg (fun A : RMat m m => A i i) he).trans (rowDiag U i))

theorem prove_claim_70 : claim_70 := by
  intro m n r U V u hr hm hn hu hv hp h
  have hm' : 0 < m := hr.trans_le hm
  have hn' : 0 < n := hr.trans_le hn
  have hmn : 0 < ((min m n : ℕ) : ℝ) := by exact_mod_cast lt_min hm' hn'
  constructor
  · intro i
    rw [leftEnergy hv]
    exact (h.1 i).trans (div_le_div_of_nonneg_left (by positivity) hmn (by exact_mod_cast min_le_left m n))
  · intro j
    have e : (∑ i, |(U * Vᵀ) i j| ^ 2) = (∑ i, |(V * Uᵀ) j i| ^ 2) := by
      rw [show V * Uᵀ = (U * Vᵀ)ᵀ by simp]
      rfl
    rw [e, leftEnergy hu]
    exact (h.2 j).trans (div_le_div_of_nonneg_left (by positivity) hmn (by exact_mod_cast min_le_right m n))

noncomputable def binTail (n : ℕ) (p t : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), if t < (k : ℝ) then
    (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k) else 0

def claim_29 : Prop :=
  ∀ (n : ℕ) (p a : ℝ), 0 < n → 0 ≤ p → p ≤ 1 → 0 < a →
    binTail n p (a * (n * p)) ≤
      Real.exp (-(a ^ 2 / (2 + 2 * a / 3)) * (n * p))

theorem refute_claim_29 : ¬ claim_29 := by
  intro H
  have h := H 2 (3/4) (5/4) (by decide) (by norm_num) (by norm_num) (by norm_num)
  norm_num [binTail, Finset.sum_range_succ] at h
  have hb := Real.add_one_le_exp (225 / 272)
  have hn : Real.exp (-(225 / 272)) < 9/16 := by
    rw [Real.exp_neg, inv_lt_iff_one_lt_mul₀ (Real.exp_pos _)]
    linarith
  norm_num at hn
  linarith

noncomputable def dists (P : Fin n → Fin k → ℝ) : RMat n n :=
  Matrix.of fun i j => Real.sqrt (∑ a, (P i a - P j a)^2)

def claim_30 : Prop :=
  (∀ (n : ℕ) (P : Fin n → Fin 2 → ℝ), (dists P).rank = 2) ∧
  (∀ (n : ℕ) (P : Fin n → Fin 3 → ℝ), (dists P).rank = 3)

theorem refute_claim_30 : ¬ claim_30 := by
  intro h
  let P : Fin 3 → Fin 2 → ℝ := ![![0,0], ![3,0], ![0,4]]
  have E : dists P = !![0,3,4; 3,0,5; 4,5,0] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [dists,P,Fin.sum_univ_two,Real.sqrt_eq_iff_eq_sq, Matrix.vecHead, Matrix.vecTail]
  have d : (dists P).det ≠ 0 := by
    rw [E, Matrix.det_fin_three]
    norm_num
  have q := h.1 3 P
  rw [Matrix.rank_of_det_ne_zero d, Fintype.card_fin] at q
  contradiction

noncomputable def coherence (U : RMat n r) : ℝ :=
  ((n : ℝ) / r) * sSup (Set.range (rowE U))

lemma maxRow {U : RMat n r} (h : 0 < n) :
    ∃ i, sSup (Set.range (rowE U)) = rowE U i ∧ ∀ j, rowE U j ≤ rowE U i := by
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin n)) (rowE U)
    ⟨⟨0,h⟩,Finset.mem_univ _⟩
  have hm : ∀ j, rowE U j ≤ rowE U i := fun j => hi j (Finset.mem_univ _)
  have h' : ∀ a ∈ Set.range (rowE U), a ≤ rowE U i := by rintro _ ⟨j,rfl⟩;exact hm j
  have hi' : rowE U i ∈ Set.range (rowE U) := ⟨i,rfl⟩
  exact ⟨i,le_antisymm (csSup_le ⟨_,hi'⟩ h') (le_csSup ⟨_,h'⟩ hi'),hm⟩

def claim_39 : Prop :=
  ∀ (n r : ℕ) (U : RMat n r), 0 < r → r ≤ n → frame U →
    1 ≤ coherence U ∧ coherence U ≤ (n:ℝ) / r ∧
    ((∀ i a, |U i a| = 1 / Real.sqrt n) → coherence U = 1) ∧
    ((∃ i, proj U * columnBasis i = columnBasis i) → coherence U = (n:ℝ) / r)

theorem prove_claim_39 : claim_39 := by
  intro n r U hr hn hu
  have hn' := hr.trans_le hn
  have hr' : (0:ℝ) < r := by exact_mod_cast hr
  have hnr : (0:ℝ) < n := by exact_mod_cast hn'
  obtain ⟨i,he,hm⟩ := maxRow (U:=U) hn'
  unfold coherence
  rw [he]
  refine ⟨?_,?_,?_,?_⟩
  · have hh : (r:ℝ) ≤ n * rowE U i := by
      calc
        _ = ∑ j, rowE U j := (frameEnergy hu).symm
        _ ≤ ∑ _ : Fin n, rowE U i := Finset.sum_le_sum (fun j _ => hm j)
        _ = _ := by simp
    rw [div_mul_eq_mul_div,le_div_iff₀ hr',one_mul]
    exact hh
  · exact mul_le_of_le_one_right (by positivity) (rowLeOne hu i)
  · intro ht
    have hd : rowE U i = r * (1 / (n:ℝ)) := by
      unfold rowE
      calc
        _ = ∑ _a : Fin r, (1:ℝ) / n := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [← sq_abs,ht,div_pow,Real.sq_sqrt (by positivity),one_pow]
        _ = _ := by simp
    rw [hd]
    field_simp
  · rintro ⟨j,hj⟩
    have hj' : rowE U j = 1 := by
      rw [← rowDiag]
      simpa [columnBasis,Matrix.mul_apply] using congrArg (fun A : RMat n 1 => A j 0) hj
    have hh := hm j
    rw [hj'] at hh
    rw [le_antisymm (rowLeOne hu i) hh, mul_one]

lemma pairingCS (A B : RMat m n) : pairing A B ^ 2 ≤ energy A * energy B := by
  simpa only [pairing,energy, Fintype.sum_prod_type, sq] using
    (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun z : Fin m × Fin n => A z.1 z.2)
      (fun z : Fin m × Fin n => B z.1 z.2))

def claim_68 : Prop :=
  ∀ (m n r : ℕ) (U : RMat m r) (V : RMat n r) (u : ℝ), 0 < r → r ≤ m → r ≤ n →
    frame U → frame V → 0 < u → aZero U V u → ∀ i j a b,
      let coeff := tangentProj U V (unitEntry i j) a b
      coeff = (proj U) a i * (if b = j then 1 else 0) +
        (proj V) b j * (if a = i then 1 else 0) - (proj U) a i * (proj V) b j ∧
      |coeff| ≤ 2 * u * r / (min m n : ℕ)

theorem prove_claim_68 : claim_68 := by
  intro m n r U V u hr hm hn hu hv hp h i j a b coeff
  refine ⟨projUnit U V i a j b,?_⟩
  have he : pairing (tangentProj U V (unitEntry a b)) (tangentProj U V (unitEntry i j)) = coeff := by
    rw [tangentAdj,tangentFixed hu hv (tangentMember hu hv _),unitPicking]
  have hi := (tangentUnitEnergy hu hv i j).trans_le (levBound hr hm hn hp h i j)
  have ha := (tangentUnitEnergy hu hv a b).trans_le (levBound hr hm hn hp h a b)
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs,← he,pow_two (2 * u * r / ((min m n : ℕ) : ℝ))]
  exact (pairingCS _ _).trans (mul_le_mul ha hi (energyNonneg _) (by positivity))

def claim_47 : Prop :=
  ∀ (n : ℕ) (X : RMat n n), 0 < n →
    ∀ h : X.PosSemidef,
      nuc X = (∑ i, h.isHermitian.eigenvalues i) ∧ nuc X = X.trace

theorem prove_claim_47 : claim_47 := by
  intro n X hn h
  let U : RMat n n := h.isHermitian.eigenvectorUnitary
  have hu : frame U := by
    have hh := Unitary.coe_star_mul_self h.isHermitian.eigenvectorUnitary
    simpa only [frame,U,Matrix.star_eq_conjTranspose,Matrix.conjTranspose_eq_transpose_of_trivial] using hh
  have hs : thinSVD X U U h.isHermitian.eigenvalues := by
    refine ⟨hu,hu,h.eigenvalues_nonneg,?_⟩
    simpa [singularExpansion,U,Unitary.conjStarAlgAut_apply,Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial,Function.comp_def] using h.isHermitian.spectral_theorem
  have he := svdNuc hn hs
  exact ⟨he,he.trans (by simpa using h.isHermitian.trace_eq_sum_eigenvalues.symm)⟩

def asCol (x : Fin n → ℝ) : RMat n 1 := Matrix.of fun i _ => x i

lemma normColSq (x : Fin n → ℝ) : ‖asCol x‖ * ‖asCol x‖ = ∑ i, x i ^ 2 := by
  have hg : (asCol x)ᵀ * asCol x = (∑ i, x i ^ 2) • (1 : RMat 1 1) := by
    ext i j
    simp [Matrix.mul_apply,asCol,Matrix.one_apply,Subsingleton.elim i j,sq]
  rw [← gramNorm,hg,norm_smul,Real.norm_eq_abs,
    abs_of_nonneg (Finset.sum_nonneg (fun _ _ => sq_nonneg _)),idNorm _ (by decide),mul_one]

lemma colSquaredContract {W : RMat m n} (hw : ‖W‖ ≤ 1) (X : RMat n k) (j : Fin k) :
    ∑ i, ((W * X) i j) ^ 2 ≤ ∑ i, (X i j) ^ 2 := by
  have he : asCol (fun i => (W * X) i j) = W * asCol (fun i => X i j) := by
    ext i l; simp [Matrix.mul_apply,asCol]
  rw [← normColSq (fun i => (W * X) i j),← normColSq (fun i => X i j),he]
  have hle : ‖W * asCol (fun i => X i j)‖ ≤ ‖asCol (fun i => X i j)‖ :=
    (Matrix.l2_opNorm_mul _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hw)
  exact mul_self_le_mul_self (norm_nonneg _) hle

lemma energyContract {W : RMat m n} (hw : ‖W‖ ≤ 1) (X : RMat n k) :
    energy (W * X) ≤ energy X := by
  unfold energy pairing
  rw [Finset.sum_comm,Finset.sum_comm (f := fun i j => X i j * X i j)]
  exact Finset.sum_le_sum fun j _ => by simpa only [sq] using colSquaredContract hw X j

def unitaryIndex (U : Matrix (Fin n) (Fin n) ℂ) (a : ℝ) : Prop :=
  (∀ i j, n * ‖U i j‖ ^ 2 ≤ a) ∧ (∃ i j, a = n * ‖U i j‖ ^ 2)

def claim_49 : Prop :=
  ∀ (n : ℕ) (U : Matrix (Fin n) (Fin n) ℂ) (a : ℝ),
    0 < n → U ∈ Matrix.unitaryGroup (Fin n) ℂ → unitaryIndex U a →
      1 ≤ a ∧ a ≤ n ∧ ((∀ i j k l, ‖U i j‖ = ‖U k l‖) → a = 1) ∧
        (U = 1 → a = n)

theorem prove_claim_49 : claim_49 := by
  rintro n U a hn hu ⟨hb,i,j,he⟩
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hr : (∑ l, ‖U i l‖ ^ 2) = 1 := by
    have q : (U * Uᴴ) i i = ∑ l, (↑(‖U i l‖ ^ 2) : ℂ) := by
      simp [Matrix.mul_apply,Complex.mul_conj,Complex.normSq_eq_norm_sq]
    rw [show U * Uᴴ = 1 from Unitary.mul_star_self_of_mem hu,Matrix.one_apply_eq] at q
    exact_mod_cast q.symm
  have h1 : (n:ℝ) * 1 ≤ (n:ℝ) * a := by
    calc
      _ = ∑ l, (n:ℝ) * ‖U i l‖ ^ 2 := by rw [← Finset.mul_sum, hr]
      _ ≤ ∑ _ : Fin n, a := Finset.sum_le_sum fun l _ => hb i l
      _ = _ := by simp
  have h2 : a ≤ n := by
    rw [he]
    exact mul_le_of_le_one_right hn'.le (by
      nlinarith [entry_norm_bound_of_unitary hu i j, norm_nonneg (U i j)])
  refine ⟨le_of_mul_le_mul_left h1 hn',h2,?_,?_⟩
  · intro h
    rw [he]
    calc
      _ = ∑ _l : Fin n, ‖U i j‖ ^ 2 := by simp
      _ = ∑ l, ‖U i l‖ ^ 2 := Finset.sum_congr rfl fun l _ => by rw [h i j i l]
      _ = 1 := hr
  · intro h
    exact le_antisymm h2 (by simpa [h] using hb i i)

lemma pairProduct (P : RMat m k) (Q : RMat n k) (W : RMat m n) :
    pairing W (P * Qᵀ) = pairing P (W * Q) := by
  rw [pairingSwap,pairingTrace,pairingTrace,Matrix.transpose_mul,Matrix.transpose_transpose,
    Matrix.mul_assoc,Matrix.trace_mul_comm Q,Matrix.mul_assoc]

lemma pairYoung (P Q : RMat m k) : 2 * pairing P Q ≤ energy P + energy Q := by
  have h := energyNonneg (P-Q)
  unfold energy at *
  rw [pairSub,pairingSwap (P-Q) P,pairingSwap (P-Q) Q,pairSub,pairSub,pairingSwap Q P] at h
  linarith

lemma nucProduct (P : RMat m k) (Q : RMat n k) :
    2 * nuc (P * Qᵀ) ≤ energy P + energy Q := by
  obtain ⟨W,hw,he⟩ := attainedNuc (P * Qᵀ)
  rw [← he,pairProduct]
  exact (pairYoung _ _).trans (add_le_add le_rfl (energyContract hw Q))

lemma sqrtFactorEnergy {U : RMat m r} (hu : frame U) {s : Fin r → ℝ} (hs : ∀ i, 0 ≤ s i) :
    energy (U * diagonal (fun i => Real.sqrt (s i))) = ∑ i, s i := by
  unfold energy
  rw [pairingTrace,Matrix.transpose_mul,Matrix.diagonal_transpose,
    Matrix.mul_assoc,← Matrix.mul_assoc Uᵀ,show Uᵀ * U = 1 from hu,Matrix.one_mul]
  rw [Matrix.diagonal_mul_diagonal,Matrix.trace_diagonal]
  exact Finset.sum_congr rfl fun i _ => Real.mul_self_sqrt (hs i)

lemma factorMinimum :
  ∀ (m n r : ℕ) (X : RMat m n) (U : RMat m r) (V : RMat n r) (s : Fin r → ℝ),
    0 < r → thinSVD X U V s →
    (∃ (P : RMat m r) (Q : RMat n r), X = P * Qᵀ ∧ energy P + energy Q = 2 * nuc X) ∧
    (∀ (d : ℕ) (P : RMat m d) (Q : RMat n d), X = P * Qᵀ → 2 * nuc X ≤ energy P + energy Q)
 := by
  intro m n r X U V s hr hs
  refine ⟨?_,fun d P Q he => he.symm ▸ nucProduct P Q⟩
  have hx := svdNuc hr hs
  obtain ⟨hu,hv,hp,he⟩ := hs
  let D := diagonal (fun i => Real.sqrt (s i))
  have h2 : D * D = diagonal s := by
    unfold D
    rw [Matrix.diagonal_mul_diagonal]
    congr 1; funext i
    exact Real.mul_self_sqrt (hp i)
  refine ⟨U * D,V * D,?_,?_⟩
  · rw [Matrix.transpose_mul,show Dᵀ = D from Matrix.diagonal_transpose _,← Matrix.mul_assoc,
      Matrix.mul_assoc U D,h2]
    exact he
  · unfold D
    rw [sqrtFactorEnergy hu hp,sqrtFactorEnergy hv hp,hx,two_mul]

lemma psdFactors {A : RMat m m} {B : RMat n n} {X : RMat m n}
    (h : (fromBlocks A X Xᵀ B).PosSemidef) :
    ∃ (P : RMat m (m+n)) (Q : RMat n (m+n)), A = P * Pᵀ ∧ X = P * Qᵀ ∧ B = Q * Qᵀ := by
  let Z := fromBlocks A X Xᵀ B
  let W : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ := h.isHermitian.eigenvectorUnitary
  let s := h.isHermitian.eigenvalues
  let D := diagonal (fun i => Real.sqrt (s i))
  have hd : D * D = diagonal s := by
    unfold D
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    exact Real.mul_self_sqrt (h.eigenvalues_nonneg i)
  let L := W * D
  have hL : L * Lᵀ = Z := by
    unfold L
    rw [Matrix.transpose_mul,show Dᵀ = D from Matrix.diagonal_transpose _,← Matrix.mul_assoc,
      Matrix.mul_assoc W D,hd]
    symm
    simpa [Z,W,s,Unitary.conjStarAlgAut_apply,Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial,Function.comp_def] using h.isHermitian.spectral_theorem
  let e : Fin (m+n) ≃ (Fin m ⊕ Fin n) := finSumFinEquiv.symm
  refine ⟨L.submatrix Sum.inl e, L.submatrix Sum.inr e,?_,?_,?_⟩
  all_goals
    rw [Matrix.transpose_submatrix,Matrix.submatrix_mul_equiv,hL]
    rfl

lemma gramBlock (P : RMat m r) (Q : RMat n r) :
    (fromBlocks (P * Pᵀ) (P * Qᵀ) (P * Qᵀ)ᵀ (Q * Qᵀ)).PosSemidef := by
  let L : Matrix (Fin m ⊕ Fin n) (Fin r) ℝ := Matrix.of (Sum.elim P Q)
  have hL : (fromBlocks (P * Pᵀ) (P * Qᵀ) (P * Qᵀ)ᵀ (Q * Qᵀ)) = L * Lᵀ := by
    rw [Matrix.transpose_mul, Matrix.transpose_transpose]
    ext i j
    cases i <;> cases j <;> rfl
  rw [hL]
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.posSemidef_self_mul_conjTranspose L

lemma traceGram (P : RMat m r) : (P * Pᵀ).trace = energy P := by
  rw [Matrix.trace_mul_comm,energy,pairingTrace]

def claim_48 : Prop :=
  ∀ (m n r : ℕ) (X : RMat m n) (U : RMat m r) (V : RMat n r) (s : Fin r → ℝ),
    0 < r → thinSVD X U V s →
    IsLeast {t : ℝ | ∃ (A : RMat m m) (B : RMat n n),
      (fromBlocks A X Xᵀ B).PosSemidef ∧ t = A.trace + B.trace} (2 * nuc X)

theorem prove_claim_48 : claim_48 := by
  intro m n r X U V s hr hs
  constructor
  · obtain ⟨P,Q,hx,he⟩ := (factorMinimum m n r X U V s hr hs).1
    refine ⟨P * Pᵀ,Q * Qᵀ,?_,?_⟩
    · rw [hx]; exact gramBlock P Q
    · rw [traceGram,traceGram,he]
  · rintro _ ⟨A,B,h,rfl⟩
    obtain ⟨P,Q,hA,hX,hB⟩ := psdFactors h
    rw [hA,hB,traceGram,traceGram,hX]
    exact nucProduct P Q

lemma energyAsCol (x : Fin n → ℝ) : energy (asCol x) = ∑ i, x i ^ 2 := by
  simp [energy,pairing,asCol,sq]

lemma opColumnTest (A : RMat m n) (b : ℝ) (hb : 0 ≤ b)
    (h : ∀ x : Fin n → ℝ, (∑ i, ((A *ᵥ x) i)^2) ≤ b^2 * ∑ j, (x j)^2) :
    ‖A‖ ≤ b := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ hb (fun x => ?_)
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hb (norm_nonneg _))).mp ?_
  rw [EuclideanSpace.real_norm_sq_eq,mul_pow,EuclideanSpace.real_norm_sq_eq]
  exact h x

lemma contractionOfDual {W : RMat m n} (hw : ∀ X, pairing W X ≤ nuc X) : ‖W‖ ≤ 1 := by
  apply opColumnTest _ _ zero_le_one
  intro x
  have h := hw ((W * asCol x) * (asCol x)ᵀ)
  have hc := nucProduct (W * asCol x) (asCol x)
  rw [pairProduct] at h
  have hle : energy (W * asCol x) ≤ energy (asCol x) := by
    change energy (W * asCol x) ≤ _ at h
    linarith
  have he : W * asCol x = asCol (W *ᵥ x) := by
    ext i j; simp [asCol,Matrix.mul_apply,Matrix.mulVec,dotProduct]
  rw [he,energyAsCol,energyAsCol] at hle
  simpa using hle

lemma nucZero : nuc (0 : RMat m n) = 0 := by
  refine le_antisymm (nucUpper _ _ fun W _ => by simp [pairing]) ?_
  simpa [pairing] using pairingFeasible (0 : RMat m n) 0 (by simp)

lemma subgradDual {X W : RMat m n} (h : nucSubgrad X W) :
    pairing W X = nuc X ∧ ‖W‖ ≤ 1 := by
  have h0 := h 0
  rw [pairSub,nucZero,show pairing W 0 = 0 by simp [pairing]] at h0
  have h1 := h (X+X)
  rw [add_sub_cancel_left] at h1
  have h2 : nuc (X + X) ≤ nuc X + nuc X := by
    refine nucUpper _ _ fun Y hy => ?_
    rw [pairAdd]
    exact add_le_add (pairingFeasible _ _ hy) (pairingFeasible _ _ hy)
  have he : pairing W X = nuc X := by linarith
  refine ⟨he,contractionOfDual fun A => ?_⟩
  have ha := h A
  rw [pairSub,he] at ha
  linarith

lemma frameMatch {U : RMat m r} {V : RMat n r} {W : RMat m n}
    (hu : frame U) (hv : frame V) (hw : ‖W‖ ≤ 1)
    (hd : ∀ j, (Uᵀ * W * V) j j = 1) : W * V = U := by
  have he : pairing U (W * V) = (r:ℝ) := by
    rw [pairingTrace,← Matrix.mul_assoc]
    simp [Matrix.trace,hd]
  have hU : energy U = (r:ℝ) := by
    unfold energy
    rw [pairingTrace,show Uᵀ * U = 1 from hu]
    simp
  have hV : energy V = (r:ℝ) := by
    unfold energy
    rw [pairingTrace,show Vᵀ * V = 1 from hv]
    simp
  exact energyUnique U (W * V) (he.trans hU.symm)
    ((energyContract hw V).trans (hV.trans hU.symm).le)

def claim_58 : Prop :=
  ∀ (m n r : ℕ) (U : RMat m r) (V : RMat n r) (s : Fin r → ℝ)
    (X Y : RMat m n), 0 < r → thinSVD X U V s → (∀ j, 0 < s j) →
    (nucSubgrad X Y ↔
      ∃ W : RMat m n, Y = U * Vᵀ + W ∧ Uᵀ * W = 0 ∧ W * V = 0 ∧ ‖W‖ ≤ 1)

theorem prove_claim_58 : claim_58 := by
  intro m n r U V s X Y hr hs hp
  constructor
  · intro h
    obtain ⟨he,hy⟩ := subgradDual h
    rw [svdNuc hr hs] at he
    obtain ⟨hu,hv,_,rfl⟩ := hs
    rw [svdPair] at he
    have hb : ∀ j, (Uᵀ * Y * V) j j ≤ 1 := by
      intro j
      apply (le_abs_self _).trans
      apply (opEntryLe _ j j).trans
      calc
        _ ≤ ‖Uᵀ * Y‖ * ‖V‖ := Matrix.l2_opNorm_mul _ _
        _ ≤ ‖Uᵀ‖ * ‖Y‖ * ‖V‖ := mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
        _ ≤ 1 := by simpa [realTransNorm,frameNorm hu hr,frameNorm hv hr] using hy
    have hd : ∀ j, (Uᵀ * Y * V) j j = 1 := by
      intro j
      apply le_antisymm (hb j)
      by_contra! hneg
      apply ne_of_lt _ he
      apply Finset.sum_lt_sum
      · intro i _
        simpa using mul_le_mul_of_nonneg_right (hb i) (hp i).le
      · exact ⟨j,Finset.mem_univ _,by simpa using mul_lt_mul_of_pos_right hneg (hp j)⟩
    have h1 := frameMatch hu hv hy hd
    have h2 : Yᵀ * U = V := by
      apply frameMatch hv hu (show ‖Yᵀ‖ ≤ 1 by rw [realTransNorm]; exact hy)
      intro j
      rw [show Vᵀ * Yᵀ * U = (Uᵀ * Y * V)ᵀ by simp [Matrix.mul_assoc]]
      exact hd j
    have h3 : Uᵀ * Y = Vᵀ := by
      simpa only [Matrix.transpose_mul,Matrix.transpose_transpose] using congrArg Matrix.transpose h2
    have hl : Uᵀ * (Y - U * Vᵀ) = 0 := by
      rw [Matrix.mul_sub,h3,← Matrix.mul_assoc,show Uᵀ * U = 1 from hu,Matrix.one_mul,sub_self]
    have hv' : (Y - U * Vᵀ) * V = 0 := by
      rw [Matrix.sub_mul,h1,Matrix.mul_assoc,show Vᵀ * V = 1 from hv,Matrix.mul_one,sub_self]
    refine ⟨Y - U * Vᵀ,by abel,hl,hv',?_⟩
    have ht : tangent U V (U * Vᵀ) := ⟨Vᵀ,0,by rw [Matrix.zero_mul,add_zero]⟩
    have heq : perpProj U V (Y - U * Vᵀ) = perpProj U V Y - perpProj U V (U * Vᵀ) := by
      simp only [perpId, Matrix.mul_sub,Matrix.sub_mul]
      abel
    rw [perpFixed hl hv',(tangentPerp hu hv _).mp ht,sub_zero] at heq
    rw [heq]
    exact (perpBound hu hv Y).trans hy
  · rintro ⟨W,rfl,hl,ho,hw⟩
    exact faceSubgrad hr hs hl ho hw

def schur (A B : RMat m n) : RMat m n := Matrix.of fun i j => A i j * B i j

def factorCosts (B : RMat m n) : Set ℝ :=
  {t | ∃ (d : ℕ) (X : RMat m d) (Y : RMat n d), B = X * Yᵀ ∧ t = rowSize X * rowSize Y}

noncomputable def fNorm (B : RMat m n) : ℝ := sInf (factorCosts B)

lemma rowSizeGE (X : RMat m r) (i : Fin m) : rowE X i ≤ rowSize X ^ 2 := by
  obtain ⟨j,hj,hb⟩ := maxRow (U:=X) ((Nat.zero_le _).trans_lt i.isLt)
  rw [rowSize,hj,Real.sq_sqrt (rowNonneg X j)]
  exact hb i

lemma opVecBound (A : RMat m n) (x : Fin n → ℝ) :
    ∑ i, ((A *ᵥ x) i)^2 ≤ ‖A‖ ^ 2 * ∑ j, x j ^ 2 := by
  have he : A * asCol x = asCol (A *ᵥ x) := by
    ext i j; simp [asCol,Matrix.mul_apply,Matrix.mulVec,dotProduct]
  rw [← normColSq (A *ᵥ x),← normColSq x, ← he,← sq,← sq,← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (Matrix.l2_opNorm_mul A (asCol x)) _

lemma schurBound (A : RMat m n) (X : RMat m r) (Y : RMat n r) :
    ‖schur A (X * Yᵀ)‖ ≤ ‖A‖ * (rowSize X * rowSize Y) := by
  have hx : 0 ≤ rowSize X := Real.sqrt_nonneg _
  have hy : 0 ≤ rowSize Y := Real.sqrt_nonneg _
  refine opColumnTest _ _ (by positivity) fun x => ?_
  let g := fun (a : Fin r) (j : Fin n) => Y j a * x j
  have e : ∀ i, (schur A (X * Yᵀ) *ᵥ x) i = ∑ a, X i a * (A *ᵥ g a) i := by
    intro i
    simp only [schur,Matrix.mulVec,dotProduct,Matrix.of_apply,Matrix.mul_apply,Matrix.transpose_apply,
      Finset.mul_sum,Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun j _ => ?_
    dsimp [g]
    ring
  calc
    _ ≤ ∑ i : Fin m, rowSize X ^ 2 * ∑ a, ((A *ᵥ g a) i)^2 := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [e]
      exact (Finset.sum_mul_sq_le_sq_mul_sq _ (fun a => X i a) (fun a => (A *ᵥ g a) i)).trans
        (mul_le_mul_of_nonneg_right (rowSizeGE X i) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    _ = rowSize X ^ 2 * ∑ a, ∑ i, ((A *ᵥ g a) i)^2 := by
      rw [← Finset.mul_sum,Finset.sum_comm]
    _ ≤ rowSize X ^ 2 * ∑ a, ‖A‖ ^ 2 * ∑ j, (g a j)^2 :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => opVecBound A (g a)) (sq_nonneg _)
    _ = rowSize X ^ 2 * (‖A‖ ^ 2 * ∑ j, rowE Y j * (x j)^2) := by
      rw [← Finset.mul_sum,Finset.sum_comm]
      simp only [rowE,g,mul_pow,Finset.sum_mul]
    _ ≤ rowSize X ^ 2 * (‖A‖ ^ 2 * ∑ j, rowSize Y ^ 2 * (x j)^2) := by
      gcongr with j
      exact rowSizeGE Y j
    _ = _ := by rw [← Finset.mul_sum];ring

def claim_24 : Prop :=
  ∀ (m n : ℕ) (A B : RMat m n), 0 < m → 0 < n →
    ‖schur A B‖ ≤ ‖A‖ * fNorm B

theorem prove_claim_24 : claim_24 := by
  intro m n A B hm hn
  by_cases ha : A = 0
  · rw [ha,show schur 0 B = 0 by ext; simp [schur], norm_zero,zero_mul]
  · have h : 0 < ‖A‖ := norm_pos_iff.mpr ha
    rw [mul_comm,← div_le_iff₀ h]
    have hn' : (factorCosts B).Nonempty :=
      ⟨_,n,B,1,by rw [Matrix.transpose_one,Matrix.mul_one],rfl⟩
    apply le_csInf hn'
    rintro _ ⟨d,X,Y,rfl,rfl⟩
    rw [div_le_iff₀ h,mul_comm]
    exact schurBound A X Y

noncomputable def offMatrix (U V : RMat n r) (p : ℝ) : RMat n n :=
  Matrix.of fun i j =>
    p⁻¹ * (tangentProj U V (weightedLeverage U V (U * Vᵀ)) i j -
      (U * Vᵀ) i j * leverage U V i j ^ 2)

lemma offAsSum (U V : RMat n r) (p : ℝ) (i j : Fin n) :
    offMatrix U V p i j =
      p⁻¹ * ∑ a, ∑ b, if i = a ∧ j = b then 0 else
        (U * Vᵀ) a b * leverage U V a b * tangentProj U V (unitEntry a b) i j := by
  let E := U * Vᵀ
  let Z := weightedLeverage U V E
  have he : tangentProj U V Z i j = pairing Z (tangentProj U V (unitEntry i j)) := by
    rw [← unitPicking i j (tangentProj U V Z),← tangentAdj,pairingSwap]
  have hc : ∀ a b, tangentProj U V (unitEntry i j) a b = tangentProj U V (unitEntry a b) i j := by
    intro a b
    rw [← unitPicking a b (tangentProj U V (unitEntry i j)),← tangentAdj, pairingSwap,unitPicking]
  have hd : tangentProj U V (unitEntry i j) i j = leverage U V i j := by
    rw [projUnit,rowDiag,rowDiag];simp [leverage]
  let T := fun a b => E a b * leverage U V a b * tangentProj U V (unitEntry a b) i j
  have ht : E i j * leverage U V i j ^ 2 =
        ∑ a, ∑ b, if i = a ∧ j = b then T a b else 0 := by
    simp [ite_and,T,hd,sq,mul_assoc]
  change p⁻¹ * (tangentProj U V Z i j - E i j * leverage U V i j ^ 2) = _
  rw [he,ht]
  congr 1
  unfold pairing
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [hc]
  by_cases h : i = a ∧ j = b <;> simp [Z,weightedLeverage,T,h,E]

lemma absMaxBound (A : RMat m n) (i : Fin m) (j : Fin n) : |A i j| ≤ maxAbs A := by
  apply le_csSup _ (show |A i j| ∈ {t | ∃ a b, t = |A a b|} from ⟨i,j,rfl⟩)
  exact ⟨‖A‖,by rintro _ ⟨a,b,rfl⟩;exact opEntryLe A a b⟩

lemma maxBound {A : RMat m n} {c : ℝ} (hm : 0 < m) (hn : 0 < n)
    (h : ∀ i j, |A i j| ≤ c) : maxAbs A ≤ c := by
  unfold maxAbs
  refine csSup_le ⟨_,⟨0,hm⟩,⟨0,hn⟩,rfl⟩ ?_
  rintro _ ⟨i,j,rfl⟩
  exact h i j

lemma tangentNorm {U : RMat m r} {V : RMat n r} (hu : frame U) (hv : frame V) (X : RMat m n) :
    ‖tangentProj U V X‖ ≤ 2 * ‖X‖ := by
  have he : tangentProj U V X = X - perpProj U V X := by unfold perpProj; abel
  rw [he,two_mul]
  exact (norm_sub_le _ _).trans (add_le_add le_rfl (perpBound hu hv _))

def claim_23 : Prop :=
  ∀ (n r : ℕ) (U V : RMat n r) (u p : ℝ), 0 < r → r ≤ n → frame U → frame V →
    0 < u → aZero U V u → 0 < p → p ≤ 1 →
    maxAbs (offMatrix U V p) ≤
      (u * r / (n * p)) * (3 * maxAbs (U * Vᵀ) + 2 * u * r / n)

theorem prove_claim_23 : claim_23 := by
  intro n r U V u p hr hn hu hv hpos h hp hq
  let c := u * r / n
  let E := U * Vᵀ
  let D := diagonal (rowE U)
  let F := diagonal (rowE V)
  let L := D * E + E * F
  let W := D * E * F
  have hc : 0 ≤ c := by dsimp [c];positivity
  have hd : ‖D‖ ≤ c := diagRows hc h.1
  have hf : ‖F‖ ≤ c := diagRows hc h.2
  have hw : ‖W‖ ≤ c^2 := by
    calc
      _ ≤ ‖D * E‖ * ‖F‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ (‖D‖ * ‖E‖) * ‖F‖ := mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
      _ ≤ (c * 1) * c := by
        have he : ‖E‖ ≤ 1 := normUV hu hv hr
        gcongr
      _ = _ := by ring
  have ht : tangent U V L := by
    refine ⟨Vᵀ * F,D * U,?_⟩
    dsimp [L,E]
    simp only [Matrix.mul_assoc,add_comm]
  have he : weightedLeverage U V E = L - W := by
    ext i j; simp [L,W,D,F,weightedLeverage,leverage]; ring
  have hpr : tangentProj U V (weightedLeverage U V E) = L - tangentProj U V W := by
    rw [he]
    have hl := tangentFixed hu hv ht
    rw [show tangentProj U V (L-W) = tangentProj U V L - tangentProj U V W by
      simp only [tangentProj,Matrix.mul_sub,Matrix.sub_mul];abel,hl]
  have hn0 := hr.trans_le hn
  change maxAbs (offMatrix U V p) ≤ u * r / ((n:ℝ)*p) * (3 * maxAbs E + 2 * u * r / n)
  rw [show u * (r:ℝ) / (n*p) * (3 * maxAbs E + 2*u*r/n) =
    p⁻¹ * (3*c * maxAbs E + 2*c^2) by dsimp [c];ring]
  apply maxBound hn0 hn0
  intro i j
  change |p⁻¹ * (tangentProj U V (weightedLeverage U V E) i j - E i j * leverage U V i j ^ 2)| ≤ _
  rw [abs_mul, abs_of_pos (inv_pos.mpr hp),hpr,Matrix.sub_apply]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hL : L i j = (rowE U i + rowE V j) * E i j := by simp [L,D,F];ring
  have h0 : 0 ≤ leverage U V i j := by
    unfold leverage
    nlinarith [rowNonneg U i, rowNonneg V j, rowLeOne hu i]
  have h1 : leverage U V i j ≤ 1 := by
    unfold leverage
    nlinarith [rowLeOne hu i,rowLeOne hv j]
  let z := rowE U i + rowE V j - leverage U V i j ^ 2
  have hz : 0 ≤ z := by
    have hs : leverage U V i j ^ 2 ≤ leverage U V i j := by nlinarith
    have hl : leverage U V i j ≤ rowE U i + rowE V j :=
      sub_le_self _ (mul_nonneg (rowNonneg U i) (rowNonneg V j))
    exact sub_nonneg.mpr (hs.trans hl)
  have hz' : z ≤ 3*c := by
    have hi : rowE U i ≤ c := h.1 i
    have hj : rowE V j ≤ c := h.2 j
    unfold z;linarith [sq_nonneg (leverage U V i j)]
  rw [hL,show (rowE U i + rowE V j) * E i j - tangentProj U V W i j - E i j * leverage U V i j ^ 2 =
      z * E i j - tangentProj U V W i j by unfold z;ring]
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_of_nonneg hz]
  exact add_le_add (mul_le_mul hz' (absMaxBound E i j) (abs_nonneg _) (by positivity))
    ((opEntryLe _ _ _).trans ((tangentNorm hu hv _).trans (by linarith)))

noncomputable def subsetPr (a b m : ℕ) (P : Edges a b → Prop) : ℝ := by
  classical
  exact ((Finset.univ.powersetCard m).filter P).card / (((a*b).choose m : ℕ):ℝ)

def claim_32 : Prop :=
  ∀ (n m : ℕ) (i j : Fin n), m ≤ n*n →
    let z := subsetPr n n m (fun S => agrees S (unitEntry i j) 0)
    z = 1 - (m:ℝ) / (n*n) ∧ (10*m = 9*(n*n) → z = 1/10)

theorem prove_claim_32 : claim_32 := by
  intro n m i j hm z
  classical
  have h0 := i.isLt
  have hn0 : 0 < n := by omega
  have hnn : 0 < n*n := Nat.mul_pos hn0 hn0
  have hu : (Finset.univ : Edges n n).card = n * n := by simp
  have he : ((Finset.univ : Edges n n).powersetCard m).filter (fun S => agrees S (unitEntry i j) 0)
      = ((Finset.univ : Edges n n).erase (i,j)).powersetCard m := by
    ext S
    rw [Finset.mem_filter,Finset.mem_powersetCard,Finset.mem_powersetCard]
    constructor
    · rintro ⟨⟨_,hs⟩,ha⟩
      refine ⟨?_,hs⟩
      rintro ⟨a,b⟩ hab
      apply Finset.mem_erase.mpr
      refine ⟨?_,Finset.mem_univ _⟩
      intro h
      rw [h] at hab
      simpa [unitEntry] using ha i j hab
    · rintro ⟨h,hs⟩
      refine ⟨⟨Finset.subset_univ S,hs⟩,?_⟩
      intro a b hab
      have hn := (Finset.mem_erase.mp (h hab)).1
      simp [unitEntry,show ¬ (a=i ∧ b=j) by rintro ⟨rfl,rfl⟩;contradiction]
  have hc : ((n*n-1).choose m:ℕ) * (n*n) = (n*n).choose m * (n*n-m) := by
    simpa only [Nat.sub_add_cancel hnn] using Nat.choose_mul_succ_eq (n*n-1) m
  have hd : (0:ℝ) < ((n*n).choose m:ℕ) := by exact_mod_cast Nat.choose_pos hm
  have hf : ((((n*n-1).choose m:ℕ):ℝ)) * (n*n:ℝ) =
      (((n*n).choose m:ℕ):ℝ) * (n*n-(m:ℝ)) := by
    have ht := congrArg (Nat.cast : ℕ → ℝ) hc
    push_cast [Nat.cast_sub hm] at ht
    exact ht
  have h1 : z = 1 - (m:ℝ) / (n*n) := by
    dsimp [z,subsetPr]
    rw [he,Finset.card_powersetCard,Finset.card_erase_of_mem (Finset.mem_univ _),hu]
    field_simp
    nlinarith
  refine ⟨h1,?_⟩
  intro h
  have hp : (10:ℝ)*m = 9*(n*n:ℝ) := by exact_mod_cast h
  rw [h1]
  field_simp
  nlinarith

noncomputable def cornerRankTwo (a b : Fin n) (s t : ℝ) : RMat n n :=
  let e := fun i => if i = a then (1:ℝ) else 0
  let f := fun i => if i = b then (1:ℝ) else 0
  Matrix.of fun i j =>
    s * ((e i + f i)/Real.sqrt 2) * ((e j + f j)/Real.sqrt 2) +
    t * ((e i - f i)/Real.sqrt 2) * ((e j - f j)/Real.sqrt 2)

def claim_37 : Prop :=
  ∀ (n : ℕ) (a b : Fin n), a ≠ b → ∀ s t : ℝ, 0 < s → 0 < t →
    (cornerRankTwo a b s t).rank = 2 ∧
    (∀ i j, (i ≠ a ∧ i ≠ b) ∨ (j ≠ a ∧ j ≠ b) → cornerRankTwo a b s t i j = 0) ∧
    (∀ S : Edges n n, (∀ i j, (i,j) ∈ S → (i ≠ a ∧ i ≠ b) ∨ (j ≠ a ∧ j ≠ b)) →
      agrees S (cornerRankTwo a b s t) 0)

theorem prove_claim_37 : claim_37 := by
  intro n a b hab s t hs ht
  have h : ∀ i j, (i ≠ a ∧ i ≠ b) ∨ (j ≠ a ∧ j ≠ b) → cornerRankTwo a b s t i j = 0 := by
    rintro i j (⟨h1,h2⟩|⟨h1,h2⟩) <;> simp [cornerRankTwo,h1,h2]
  refine ⟨?_,h,fun S he i j hij => h i j (he i j hij)⟩
  let X := cornerRankTwo a b s t
  let f : Fin 2 → Fin n := ![a,b]
  have hl : (X.submatrix f f).det = s * t := by
    rw [Matrix.det_fin_two]
    simp [X,f,cornerRankTwo,hab,Ne.symm hab]
    have hs2 := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
    have hp2 : 0 < Real.sqrt 2 := by positivity
    field_simp
    <;> ring_nf
    <;> norm_num
    left
    rw [show Real.sqrt 2 ^ 4 = (Real.sqrt 2 ^ 2)^2 by ring,hs2]
    norm_num
  have hd : (X.submatrix f f).det ≠ 0 := by rw [hl]; positivity
  have hlo := X.rank_submatrix_le f f
  rw [Matrix.rank_of_det_ne_zero hd,Fintype.card_fin] at hlo
  apply le_antisymm _ hlo
  rw [show 2 = ({a,b} : Finset (Fin n)).card by simp [hab]]
  apply Matrix.rank_le_card_of_support_subset
  intro i hi
  by_contra he
  simp at he
  apply hi
  funext j
  exact h i j (Or.inl he)

abbrev Rows (m n : ℕ) := Fin m → Finset (Fin n)
def rowMass (p : ℝ) (s : Finset (Fin n)) : ℝ := p ^ s.card * (1-p) ^ (n-s.card)
def gridMass (p : ℝ) (S : Rows m n) : ℝ := ∏ i, rowMass p (S i)
def gridMean (p : ℝ) (F : Rows m n → ℝ) : ℝ := ∑ S, gridMass p S * F S
noncomputable def gridPr (p : ℝ) (A : Rows m n → Prop) : ℝ := by
  classical
  exact gridMean p (fun S => if A S then 1 else 0)
def binPoint (n k : ℕ) (p : ℝ) : ℝ :=
  (n.choose k : ℝ) * (p^k * (1-p)^(n-k))

lemma rowProbNonneg {p : ℝ} (hp : 0 ≤ p) (hq : p ≤ 1) (s : Finset (Fin n)) :
    0 ≤ rowMass p s :=
  mul_nonneg (pow_nonneg hp _) (pow_nonneg (sub_nonneg.mpr hq) _)

lemma gridProbNonneg {p : ℝ} (hp : 0 ≤ p) (hq : p ≤ 1) (S : Rows m n) :
    0 ≤ gridMass p S := Finset.prod_nonneg fun _ _ => rowProbNonneg hp hq _

lemma totalRowMass (n : ℕ) (p : ℝ) : ∑ s : Finset (Fin n), rowMass p s = 1 := by
  have h : (Finset.univ : Finset (Finset (Fin n))) = (Finset.univ : Finset (Fin n)).powerset := by
    ext; simp
  rw [h]
  unfold rowMass
  rw [Finset.sum_powerset_apply_card (fun j => p^j * (1-p)^(n-j)), Finset.card_univ,
    Fintype.card_fin]
  calc
    _ = (p+(1-p))^n := by
      rw [add_pow]
      exact Finset.sum_congr rfl fun j _ => by rw [nsmul_eq_mul,mul_comm]
    _ = 1 := by simp

lemma totalGridMass (m n : ℕ) (p : ℝ) : ∑ S : Rows m n, gridMass p S = 1 := by
  rw [show (∑ S : Rows m n, gridMass p S) =
    ∏ _ : Fin m, ∑ s : Finset (Fin n), rowMass p s from
    (Fintype.prod_sum (fun (_ : Fin m) (s : Finset (Fin n)) => rowMass p s)).symm]
  simp [totalRowMass]

lemma exactRowCount (n k : ℕ) (p : ℝ) :
    (∑ s : Finset (Fin n), if s.card = k then rowMass p s else 0) = binPoint n k p := by
  have h : Finset.univ.filter (fun s : Finset (Fin n) => s.card = k) =
      Finset.powersetCard k (Finset.univ : Finset (Fin n)) := by
    ext; simp
  rw [← Finset.sum_filter,h]
  calc
    _ = ∑ _s ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)), p ^ k * (1-p)^(n-k) := by
      apply Finset.sum_congr rfl
      intro s hs
      unfold rowMass
      rw [(Finset.mem_powersetCard.mp hs).2]
    _ = _ := by simp [Finset.card_powersetCard,binPoint]

def awayMass (k : ℕ) (p : ℝ) (s : Finset (Fin n)) : ℝ :=
  if s.card = k then 0 else rowMass p s

lemma totalAwayMass (n k : ℕ) (p : ℝ) :
    (∑ s : Finset (Fin n), awayMass k p s) = 1 - binPoint n k p := by
  rw [← totalRowMass n p,← exactRowCount,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  unfold awayMass
  split <;> simp

lemma noMatchProb (m n k : ℕ) (p : ℝ) :
    (∑ S : Rows m n, ∏ i, awayMass k p (S i)) = (1 - binPoint n k p)^m := by
  have h := Fintype.prod_sum (fun (_ : Fin m) (s : Finset (Fin n)) => awayMass k p s)
  simpa [totalAwayMass] using h.symm

lemma atLeastFour {b : ℝ} (hb : 0 ≤ b) (hu : b ≤ 1) (hn : (4/3:ℝ) ≤ n * b) :
    (1-b)^n ≤ 3/7 := by
  have h : (7/3:ℝ) ≤ (1+b)^n := by linarith [one_add_mul_le_pow (show -2 ≤ b by linarith) n]
  have q : (1-b)^n * (1+b)^n ≤ 1 := by
    rw [← mul_pow]
    exact pow_le_one₀ (by nlinarith) (by nlinarith)
  linarith [mul_le_mul_of_nonneg_left h (pow_nonneg (sub_nonneg.mpr hu) n)]

lemma oneMinusExp {p : ℝ} (hp : 0 ≤ p) (hu : p < 1) :
    Real.exp (-(p/(1-p))) ≤ 1-p := by
  have hh : 0 < 1-p := by linarith
  rw [Real.exp_neg,inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
  have h := Real.add_one_le_exp (p/(1-p))
  have hq := mul_le_mul_of_nonneg_right h hh.le
  rw [add_mul,div_mul_cancel₀ _ hh.ne'] at hq
  linarith

lemma binLower {p : ℝ} (hp : 0 ≤ p) (hu : p < 1) (hk : k ≤ n) :
    (((n:ℝ)+1-k) * p)^k * Real.exp (-((n:ℝ)*p/(1-p))) ≤
      (k.factorial : ℝ) * binPoint n k p := by
  have hc : (((n:ℝ)+1-k) * p)^k ≤ (k.factorial : ℝ) * n.choose k * p^k := by
    rw [mul_pow]
    apply mul_le_mul_of_nonneg_right _ (pow_nonneg hp _)
    have h := Nat.pow_sub_le_descFactorial n k
    rw [Nat.descFactorial_eq_factorial_mul_choose] at h
    have h1 : (((n+1-k : ℕ):ℝ)) ^ k ≤ (k.factorial : ℝ) * n.choose k := by exact_mod_cast h
    rw [Nat.cast_sub (by omega),Nat.cast_add,Nat.cast_one] at h1
    exact h1
  have ht : Real.exp (-((n:ℝ)*p/(1-p))) ≤ (1-p)^(n-k) := by
    rw [show -((n:ℝ)*p/(1-p)) = n * (-(p/(1-p))) by ring,Real.exp_nat_mul]
    exact (pow_le_pow_left₀ (Real.exp_pos _).le (oneMinusExp hp hu) n).trans
      (pow_le_pow_of_le_one (by linarith) (by linarith) (Nat.sub_le n k))
  apply (mul_le_mul hc ht (Real.exp_pos _).le (by positivity)).trans_eq
  unfold binPoint
  ring

lemma hardBinPoint (n : ℕ) (p : ℝ) (hn : n = 2^50) (hp : p = 70 / n) :
    (4/3:ℝ) ≤ n * binPoint n 144 p := by
  have hn' : (n:ℝ) = 1125899906842624 := by rw [hn];norm_num
  have hp' : p = 70 / 1125899906842624 := by rw [hp,hn']
  have hp0 : 0 ≤ p := by rw [hp'];norm_num
  have hp1 : p < 1 := by rw [hp'];norm_num
  have ha : (6999/100:ℝ) ≤ ((n:ℝ)+1-144)*p := by rw [hn',hp'];norm_num
  have hb : (n:ℝ)*p/(1-p) ≤ 71 := by rw [hn',hp'];norm_num
  have he : (1:ℝ)/(68/25)^71 ≤ Real.exp (-((n:ℝ)*p/(1-p))) := by
    rw [Real.exp_neg,← one_div]
    apply one_div_le_one_div_of_le (Real.exp_pos _)
    apply (Real.exp_le_exp.mpr hb).trans
    have ht : Real.exp 71 = (Real.exp 1)^71 := by
      simpa using (Real.exp_nat_mul 71 1)
    rw [ht]
    exact pow_le_pow_left₀ (Real.exp_pos _).le (by linarith [Real.exp_one_lt_d9]) _
  have h0 := binLower hp0 hp1 (show 144 ≤ n by rw [hn];norm_num)
  have h1 := (mul_le_mul (pow_le_pow_left₀ (by norm_num) ha 144) he (by positivity) (by positivity)).trans
    (by simpa only [Nat.cast_ofNat] using h0 : _ ≤ ((144:ℕ).factorial:ℝ) * binPoint n 144 p)
  have hf : (144:ℕ).factorial = 5550293832739304789551054660550388117999982337982762871343070903773209740507907044212761943998894132603029642967578724274573160149321818341878907651093495984407926316593053871805976798524658790357488383743402086236160000000000000000000000000000000000 := by decide +kernel
  rw [hf] at h1
  rw [hn']
  norm_num at h1
  linarith only [h1]

def sampledRow (E : RMat m n) (S : Rows m n) (i : Fin m) : ℝ :=
  ∑ j ∈ S i, E i j ^ 2

noncomputable def peakRow (E : RMat m n) (S : Rows m n) : ℝ :=
  sSup (Set.range (sampledRow E S))

lemma peakLeAt (E : RMat m n) (S : Rows m n) (i : Fin m) :
    sampledRow E S i ≤ peakRow E S :=
  le_csSup (Set.finite_range (sampledRow E S)).bddAbove ⟨i,rfl⟩

lemma peakPositive (E : RMat m n) (S : Rows m n) (h : 0 < m) : 0 ≤ peakRow E S :=
  (show 0 ≤ sampledRow E S ⟨0,h⟩ from Finset.sum_nonneg fun _ _ => sq_nonneg _).trans (peakLeAt _ _ _)

noncomputable def uniformVec (n : ℕ) : RMat n 1 := Matrix.of fun _ _ => (Real.sqrt n)⁻¹

lemma uniformFrame (hn : 0 < n) : frame (uniformVec n) := by
  have h : (0:ℝ) < n := by exact_mod_cast hn
  unfold frame
  ext i j
  simp [Matrix.mul_apply,uniformVec,Matrix.one_apply,Subsingleton.elim i j,
    ← mul_inv, Real.mul_self_sqrt h.le, h.ne']

lemma flatEntry (i j : Fin n) : (uniformVec n * (uniformVec n)ᵀ) i j = (n:ℝ)⁻¹ := by
  simp [Matrix.mul_apply,uniformVec,← mul_inv,Real.mul_self_sqrt (Nat.cast_nonneg n)]

lemma flatMax (hn : 0 < n) : maxAbs (uniformVec n * (uniformVec n)ᵀ) = (n:ℝ)⁻¹ := by
  have he : {t | ∃ i j, t = |(uniformVec n * (uniformVec n)ᵀ) i j|} = {(n:ℝ)⁻¹} := by
    ext t
    simp only [Set.mem_setOf_eq,flatEntry, abs_of_nonneg (show 0 ≤ (n:ℝ)⁻¹ by positivity),
      Set.mem_singleton_iff]
    exact ⟨fun ⟨_,_,e⟩ => e,fun h => ⟨⟨0,hn⟩,⟨0,hn⟩,h⟩⟩
  rw [maxAbs,he,csSup_singleton]

lemma thresholdLower {m n : ℕ} {p t : ℝ} (hp : 0 ≤ p) (hu : p ≤ 1)
    (ht : 0 ≤ t) (k : ℕ) (F : Rows m n → ℝ) (hp0 : ∀ S, 0 ≤ F S)
    (hlarge : ∀ S i, (S i).card = k → t ≤ F S) :
    (1-(1-binPoint n k p)^m)*t ≤ gridMean p F := by
  rw [← noMatchProb m n k p]
  conv_lhs => lhs; lhs; rw [← totalGridMass m n p]
  rw [← Finset.sum_sub_distrib,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro S _
  by_cases h : ∃ i, (S i).card = k
  · obtain ⟨i,hi⟩ := h
    have hz : ∏ i, awayMass k p (S i) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by simp [awayMass, hi])
    rw [hz, sub_zero]
    exact mul_le_mul_of_nonneg_left (hlarge S i hi) (gridProbNonneg hp hu S)
  · push Not at h
    have hq : ∏ i, awayMass k p (S i) = gridMass p S := by
      exact Finset.prod_congr rfl fun i _ => if_neg (h i)
    rw [hq,sub_self,zero_mul]
    exact mul_nonneg (gridProbNonneg hp hu S) (hp0 S)

lemma mass01 {p : ℝ} (n k : ℕ) (hp : 0 ≤ p) (hu : p ≤ 1) : 0 ≤ binPoint n k p ∧ binPoint n k p ≤ 1 := by
  constructor
  · unfold binPoint
    exact mul_nonneg (by positivity) (mul_nonneg (pow_nonneg hp _) (pow_nonneg (sub_nonneg.mpr hu) _))
  · have h : 0 ≤ ∑ s : Finset (Fin n), awayMass k p s := by
      refine Finset.sum_nonneg fun s _ => ?_
      unfold awayMass
      split
      · exact le_rfl
      · exact rowProbNonneg hp hu _
    rw [totalAwayMass] at h
    linarith

def claim_17 : Prop :=
  ∀ (n r m q : ℕ) (U V : RMat n r), 0 < r → r ≤ n → frame U → frame V →
    0 < m → m ≤ n * n →
    let p := (m:ℝ) / (n * (n:ℝ))
    let E := U * Vᵀ
    1 ≤ q → (q:ℝ) ≤ n * p → 2 * Real.log n ≤ n * p →
      gridMean p (fun S => (peakRow E S)^q) ≤ 2 * (2 * n * p * (maxAbs E)^2)^q

lemma matrixSizeFacts (n : ℕ) (hn : n = 2^50) :
    70 ≤ n ∧ 2 * Real.log n ≤ 70 := by
  subst n
  constructor
  · norm_num
  · rw [Nat.cast_pow,Nat.cast_ofNat,Real.log_pow]
    norm_num
    linarith [Real.log_two_lt_d9]

set_option maxRecDepth 4000 in
lemma peakBad (n : ℕ) (hn : n = 2^50) (p : ℝ) (he : p = 70/n)
    (F : Rows n n → ℝ) (hf : ∀ S, 0 ≤ F S)
    (hl : ∀ S i, (S i).card = 144 → (144 * ((n:ℝ)⁻¹)^2)^70 ≤ F S) :
    4 * (140 * ((n:ℝ)⁻¹)^2)^70 < gridMean p F := by
  have hn0 : 0 < n := by rw [hn];norm_num
  have hp : 0 ≤ p := by rw [he];positivity
  have hu : p ≤ 1 := by
    rw [he,div_le_iff₀ (by positivity : (0:ℝ) < n),one_mul]
    exact_mod_cast (matrixSizeFacts n hn).1
  have hmass := mass01 n 144 hp hu
  have hm := atLeastFour hmass.1 hmass.2 (hardBinPoint n p hn he)
  have hL := thresholdLower (t := ((144:ℝ) * ((n:ℝ)⁻¹)^2)^70) hp hu (by positivity) 144 F hf hl
  refine lt_of_lt_of_le ?_ hL
  have hh : (4:ℝ)/7 ≤ 1-(1-binPoint n 144 p)^n := by linarith
  refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_right hh (show 0 ≤ ((144:ℝ) * ((n:ℝ)⁻¹)^2)^70 by positivity))
  rw [mul_pow (140:ℝ), mul_pow (144:ℝ),← mul_assoc,← mul_assoc (4/7:ℝ)]
  exact mul_lt_mul_of_pos_right (by norm_num) (by positivity)

set_option maxRecDepth 4000 in
theorem refute_claim_17 : ¬ claim_17 := by
  intro h
  obtain ⟨n,hn⟩ : ∃ n : ℕ, n = 2^50 := ⟨_,rfl⟩
  have ⟨h70,hl⟩ := matrixSizeFacts n hn
  have hn0 : 0 < n := by omega
  let p := ((70*n:ℕ):ℝ) / (n * (n:ℝ))
  have hp : p = 70 / n := by unfold p;push_cast;field_simp
  have he : (n:ℝ)*p = 70 := by rw [hp];field_simp
  have hw := h n 1 (70*n) 70 (uniformVec n) (uniformVec n) (by decide) hn0
    (uniformFrame hn0) (uniformFrame hn0) (by omega) (Nat.mul_le_mul_right _ h70)
  let E := uniformVec n * (uniformVec n)ᵀ
  let F := fun S => (peakRow E S)^70
  have hg : gridMean p F ≤ 2 * (2 * n * p * (maxAbs E)^2)^70 :=
    hw (by decide) (by change (↑(70:ℕ):ℝ) ≤ (n:ℝ)*p; rw [he];norm_num) (hl.trans he.symm.le)
  rw [show (2:ℝ) * n * p = 140 by rw [mul_assoc,he];norm_num, show maxAbs E = (n:ℝ)⁻¹ from flatMax hn0] at hg
  have hg' : gridMean p F ≤ 4 * (140 * ((n:ℝ)⁻¹)^2)^70 := hg.trans (by gcongr;norm_num)
  refine (not_lt_of_ge hg') (peakBad n hn p hp F (fun S => pow_nonneg (peakPositive E S hn0) 70) ?_)
  intro S i hi
  apply pow_le_pow_left₀ (by positivity)
  have hf : sampledRow E S i = 144 * ((n:ℝ)⁻¹)^2 := by
    simp [sampledRow,E,flatEntry,hi]
  exact hf.symm.trans_le (peakLeAt E S i)

def transposeRows (S : Rows m n) : Rows n m :=
  fun j => Finset.univ.filter (fun i => j ∈ S i)

def claim_72 : Prop :=
  ∀ (a b r m : ℕ) (U : RMat a r) (V : RMat b r), 0 < r → r ≤ a → r ≤ b →
    frame U → frame V → 0 < m → m ≤ a * b →
    let n := max a b
    let p := (m:ℝ) / (a * (b:ℝ))
    let E := U * Vᵀ
    2 * Real.log n ≤ n * p →
    ∀ q : ℝ, 1 ≤ q → gridMean p (fun S =>
      max ((peakRow E S)^q) ((peakRow Eᵀ (transposeRows S))^q)) ≤
      4 * (2 * n * p * (maxAbs E)^2)^q

set_option maxRecDepth 4000 in
theorem refute_claim_72 : ¬ claim_72 := by
  intro h
  obtain ⟨n,hn⟩ : ∃ n : ℕ, n = 2^50 := ⟨_,rfl⟩
  have ⟨h70,hl⟩ := matrixSizeFacts n hn
  have hn0 : 0 < n := by omega
  let p := ((70*n:ℕ):ℝ) / (n * (n:ℝ))
  have hp : p = 70 / n := by unfold p;push_cast;field_simp
  have he : (n:ℝ)*p = 70 := by rw [hp];field_simp
  have hw := h n n 1 (70*n) (uniformVec n) (uniformVec n) (by decide) hn0 hn0
    (uniformFrame hn0) (uniformFrame hn0) (by omega) (Nat.mul_le_mul_right _ h70)
  simp only [max_self] at hw
  let E := uniformVec n * (uniformVec n)ᵀ
  let F := fun S => max ((peakRow E S)^(70:ℕ)) ((peakRow Eᵀ (transposeRows S))^(70:ℕ))
  have hg : gridMean p F ≤ 4 * (2 * n * p * (maxAbs E)^2)^70 := by
    have hw' := hw (hl.trans he.symm.le) ((70:ℕ):ℝ) (by norm_num)
    simpa only [Real.rpow_natCast] using hw'
  rw [show (2:ℝ) * n * p = 140 by rw [mul_assoc,he];norm_num,
      show maxAbs E = (n:ℝ)⁻¹ from flatMax hn0] at hg
  refine (not_lt_of_ge hg) (peakBad n hn p hp F (fun S =>
    (pow_nonneg (peakPositive E S hn0) 70).trans (le_max_left _ _)) ?_)
  intro S i hi
  apply le_max_of_le_left
  apply pow_le_pow_left₀ (by positivity)
  have hf : sampledRow E S i = 144 * ((n:ℝ)⁻¹)^2 := by
    simp [sampledRow,E,flatEntry,hi]
  exact hf.symm.trans_le (peakLeAt E S i)

def claim_50 : Prop :=
  ∀ (m n r : ℕ) (A : RMat r r) (B : RMat r n) (C : RMat m r) (D : RMat m n),
    IsUnit A → (fromBlocks A B C D).rank = r → D = C * A⁻¹ * B

theorem prove_claim_50 : claim_50 := by
  intro m n r A B C D ha hr
  letI := ha.invertible
  ext i j
  let b : RMat r 1 := Matrix.of fun a _ => B a j
  let c : RMat 1 r := Matrix.of fun _ a => C i a
  let d : RMat 1 1 := Matrix.of fun _ _ => D i j
  let f : (Fin r ⊕ Fin 1) → (Fin r ⊕ Fin m) := Sum.map id (fun _ => i)
  let g : (Fin r ⊕ Fin 1) → (Fin r ⊕ Fin n) := Sum.map id (fun _ => j)
  have he : (fromBlocks A B C D).submatrix f g = fromBlocks A b c d := by
    ext x y
    cases x <;> cases y <;> rfl
  have hl := (fromBlocks A B C D).rank_submatrix_le f g
  rw [hr,he] at hl
  have hz : (fromBlocks A b c d).det = 0 := by
    by_contra h
    rw [Matrix.rank_of_isUnit _ ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr h))] at hl
    simp at hl
  rw [Matrix.det_fromBlocks₁₁,Matrix.det_fin_one,Matrix.sub_apply] at hz
  have hd := ((Matrix.isUnit_iff_isUnit_det _).mp ha).ne_zero
  have h' := sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hd)
  rw [Matrix.invOf_eq_nonsing_inv] at h'
  simpa only [d,c,b,Matrix.of_apply,Matrix.mul_apply] using h'

noncomputable def signOf (x : ℝ) : ℝ := if x < 0 then -1 else 1

def claim_53 : Prop :=
  ∀ (m n r : ℕ) (U : RMat m r) (V : RMat n r) (s : Fin r → ℝ),
    frame U → frame V → (∀ i, s i ≠ 0) →
    thinSVD (singularExpansion U V s) (U * diagonal (signOf ∘ s)) V (fun i => |s i|) ∧
    ∀ i j, ((U * diagonal (signOf ∘ s)) * Vᵀ) i j =
      ∑ k, signOf (s k) * U i k * V j k

theorem prove_claim_53 : claim_53 := by
  intro m n r U V s hu hv _hs
  refine ⟨⟨?_,hv,fun _ => abs_nonneg _,?_⟩,?_⟩
  · unfold frame at *
    rw [Matrix.transpose_mul, show (diagonal (signOf ∘ s))ᵀ = diagonal (signOf ∘ s) by ext a b; simp [diagonal_apply,eq_comm]; split <;> simp_all, ← Matrix.mul_assoc,
      Matrix.mul_assoc _ Uᵀ U, hu, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
    have e : (fun i => (signOf ∘ s) i * (signOf ∘ s) i) = fun _ => 1 := by
      funext i
      simp only [Function.comp_apply,signOf]
      split <;> norm_num
    rw [e,diagonal_one]
  · unfold singularExpansion
    rw [Matrix.mul_assoc U (diagonal (signOf ∘ s)),Matrix.diagonal_mul_diagonal]
    have e : (fun i => (signOf ∘ s) i * |s i|) = s := by
      funext i
      by_cases h : s i < 0
      · simp [h,signOf,abs_of_neg h]
      · simp [h,signOf,abs_of_nonneg (le_of_not_gt h)]
    rw [e]
  · intro i j
    rw [Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro k _
    rw [Matrix.mul_diagonal,Matrix.transpose_apply,Function.comp_apply,mul_comm (U i k)]

def claim_76 : Prop :=
  ∀ (n : ℕ) (X : RMat n n) (S : Edges n n), X.det ≠ 0 → S ≠ univ →
    ∃ Y : RMat n n, Y.det ≠ 0 ∧ agrees S Y X ∧ Y ≠ X

theorem prove_claim_76 : claim_76 := by
  intro n X S hx hs
  have hmiss : ∃ p, p ∉ S := by
    by_contra! h
    exact hs (Finset.eq_univ_of_forall h)
  obtain ⟨⟨i,j⟩,hij⟩ := hmiss
  let f : ℝ → RMat n n := fun t => X + t • unitEntry i j
  have hc : Continuous (fun t : ℝ => (f t).det) :=
    (continuous_const.add (continuous_id.smul continuous_const)).matrix_det
  have hop : IsOpen {t : ℝ | (f t).det ≠ 0} := isOpen_ne_fun hc continuous_const
  obtain ⟨ε,hε,he⟩ := Metric.isOpen_iff.mp hop 0 (by simpa [f] using hx)
  have hb : ε/2 ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos (by positivity : 0 < ε/2)]
    linarith
  refine ⟨f (ε/2),he hb,?_,?_⟩
  · intro a b hab
    have hn : ¬ (a = i ∧ b = j) := by
      rintro ⟨rfl,rfl⟩
      exact hij hab
    simp [f,unitEntry,hn]
  · intro h
    have h0 := congrArg (fun A : RMat n n => A i j) h
    simp [f,unitEntry] at h0
    linarith

def tangentLin (U : RMat m r) (V : RMat n r) : RMat m n →ₗ[ℝ] RMat m n where
  toFun := tangentProj U V
  map_add' X Y := by
    simp only [tangentProj, Matrix.mul_add, Matrix.add_mul]
    abel
  map_smul' c X := by simp [tangentProj, Matrix.mul_smul, Matrix.smul_mul, smul_sub, smul_add]

lemma tangentLin_apply (U : RMat m r) (V : RMat n r) (X : RMat m n) :
    tangentLin U V X = tangentProj U V X := rfl

lemma traceCoord (T : RMat m n →ₗ[ℝ] RMat m n) :
    LinearMap.trace ℝ _ T = ∑ i, ∑ j, T (unitEntry i j) i j := by
  rw [LinearMap.trace_eq_matrix_trace ℝ (Matrix.stdBasis ℝ (Fin m) (Fin n)),Matrix.trace,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.diag_apply,LinearMap.toMatrix_apply,Matrix.stdBasis_eq_single]
  have h : Matrix.single i j (1:ℝ) = unitEntry i j := by
    ext a b
    simp [Matrix.single,unitEntry,eq_comm]
  rw [h]
  simp [Matrix.stdBasis]

lemma tangentTrace {U : RMat m r} {V : RMat n r} (hu : frame U) (hv : frame V) :
    LinearMap.trace ℝ _ (tangentLin U V) = ((m:ℝ)+n-r)*r := by
  rw [traceCoord]
  simp only [tangentLin_apply,projUnit,if_true,mul_one,rowDiag,Finset.sum_sub_distrib,
    Finset.sum_add_distrib,← Finset.mul_sum,frameEnergy hv,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,← Finset.sum_mul,frameEnergy hu]
  ring

def claim_31 : Prop :=
  ∀ (m n r : ℕ) (U : RMat m r) (V : RMat n r), frame U → frame V →
    (∀ X, X ∈ LinearMap.range (tangentLin U V) ↔ tangent U V X) ∧
    (Module.finrank ℝ (LinearMap.range (tangentLin U V)) : ℝ) = ((m:ℝ) + n - r) * r

theorem prove_claim_31 : claim_31 := by
  intro m n r U V hu hv
  have h : LinearMap.IsProj (LinearMap.range (tangentLin U V)) (tangentLin U V) := by
    refine ⟨fun X => ⟨X,rfl⟩,?_⟩
    rintro _ ⟨X,rfl⟩
    exact tangentFixed hu hv (tangentMember hu hv X)
  refine ⟨?_,h.trace.symm.trans (tangentTrace hu hv)⟩
  intro X
  constructor
  · rintro ⟨Y,rfl⟩
    exact tangentMember hu hv Y
  · exact fun hx => ⟨X,tangentFixed hu hv hx⟩

noncomputable def symTangentLin (U : RMat n r) : RMat n n →ₗ[ℝ] RMat n n where
  toFun X := (1/2:ℝ) • (tangentLin U U X + (tangentLin U U X)ᵀ)
  map_add' X Y := by
    rw [map_add,Matrix.transpose_add,smul_add,smul_add,smul_add,smul_add,smul_add]
    abel
  map_smul' c X := by
    simp only [map_smul,Matrix.transpose_smul,RingHom.id_apply,← smul_add]
    exact smul_comm _ _ _

lemma transTangent (U : RMat n r) (X : RMat n n) :
    (tangentLin U U X)ᵀ = tangentLin U U Xᵀ := by
  simp only [tangentLin_apply,tangentProj,Matrix.transpose_add,Matrix.transpose_sub,
    Matrix.transpose_mul,proj_sym,Matrix.mul_assoc]
  rw [add_comm]

lemma symTangentSpec {U : RMat n r} (hu : frame U) (X : RMat n n) :
    symTangentLin U X = X ↔ Xᵀ = X ∧ tangent U U X := by
  have hi : tangentLin U U (tangentLin U U X) = tangentLin U U X :=
    tangentFixed hu hu (tangentMember hu hu X)
  have ht : tangentLin U U (tangentLin U U X)ᵀ = (tangentLin U U X)ᵀ := by
    rw [← transTangent,hi]
  change (1/2:ℝ) • (tangentLin U U X + (tangentLin U U X)ᵀ) = X ↔ _
  constructor
  · intro he
    constructor
    · rw [← he, Matrix.transpose_smul,Matrix.transpose_add,Matrix.transpose_transpose,add_comm]
    · have e : tangentLin U U X = X := by
        conv => lhs; arg 2; rw [← he]
        rw [map_smul,map_add,hi,ht,he]
      rw [← e]
      exact tangentMember hu hu X
  · rintro ⟨hs,htan⟩
    rw [tangentLin_apply,tangentFixed hu hu htan,hs,← two_smul ℝ,smul_smul]
    norm_num

lemma symTangentMem {U : RMat n r} (hu : frame U) (X : RMat n n) :
    symTangentLin U (symTangentLin U X) = symTangentLin U X := by
  apply (symTangentSpec hu _).mpr
  change ((1/2:ℝ) • (tangentLin U U X + (tangentLin U U X)ᵀ))ᵀ = _ ∧ _
  constructor
  · rw [Matrix.transpose_smul,Matrix.transpose_add,Matrix.transpose_transpose,add_comm]
    rfl
  · rw [← (prove_claim_31 n n r U U hu hu).1]
    refine ⟨(1/2:ℝ) • (X + Xᵀ),?_⟩
    rw [map_smul,map_add,← transTangent]
    rfl

lemma symTrace {U : RMat n r} (hu : frame U) :
    LinearMap.trace ℝ _ (symTangentLin U) = (n:ℝ)*r - (r:ℝ)*(r-1)/2 := by
  have hc : (∑ i, ∑ j, tangentLin U U (unitEntry i j) j i) = (r:ℝ) := by
    rw [← frameEnergy hu]
    refine Finset.sum_congr rfl fun i _ => ?_
    have he : (∑ j, proj U j i * proj U i j) = rowE U i := by
      simp_rw [mul_comm (proj U _ i)]
      rw [← Matrix.mul_apply,proj_sq hu,rowDiag]
    simp only [tangentLin_apply,projUnit,Finset.sum_sub_distrib,Finset.sum_add_distrib,he]
    simp [mul_ite,rowDiag]
  have hn := tangentTrace hu hu
  rw [traceCoord] at hn ⊢
  change (∑ i, ∑ j, ((1/2:ℝ) • (tangentLin U U (unitEntry i j) +
    (tangentLin U U (unitEntry i j))ᵀ)) i j) = _
  simp only [Matrix.smul_apply,smul_eq_mul,Matrix.add_apply,Matrix.transpose_apply,
    ← Finset.mul_sum,Finset.sum_add_distrib,hn,hc]
  ring

def claim_75 : Prop :=
  ∀ (n r : ℕ) (U : RMat n r), frame U →
    (∀ X, X ∈ LinearMap.range (symTangentLin U) ↔ Xᵀ = X ∧ tangent U U X) ∧
    (Module.finrank ℝ (LinearMap.range (symTangentLin U)) : ℝ) = (n:ℝ)*r - (r:ℝ)*(r-1)/2 ∧
    (Module.finrank ℝ (LinearMap.range (symTangentLin (1 : RMat n n))) : ℝ) = (n:ℝ)*(n+1)/2

lemma symFinrank {U : RMat n r} (hu : frame U) :
    (Module.finrank ℝ (LinearMap.range (symTangentLin U)) : ℝ) = (n:ℝ)*r - (r:ℝ)*(r-1)/2 := by
  have h : LinearMap.IsProj (LinearMap.range (symTangentLin U)) (symTangentLin U) := by
    refine ⟨fun X => ⟨X,rfl⟩,?_⟩
    rintro _ ⟨X,rfl⟩
    exact symTangentMem hu X
  exact h.trace.symm.trans (symTrace hu)

theorem prove_claim_75 : claim_75 := by
  intro n r U hu
  refine ⟨?_,symFinrank hu,?_⟩
  · intro X
    rw [← symTangentSpec hu]
    constructor
    · rintro ⟨X,rfl⟩
      exact symTangentMem hu X
    · exact fun h => ⟨X,h⟩
  · rw [symFinrank (show frame (1:RMat n n) by simp [frame])]
    ring

noncomputable def maxVec (y : Fin k → Fin n → ℝ) : ℝ :=
  sSup (Set.range (fun i => Real.sqrt (∑ j, (y i j)^2)))

def claim_64 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (d k : ℕ) (y : Fin k → Fin d → ℝ) (p : ℝ),
    0 < d → 0 < k → 0 < p → p ≤ 1 →
    let b := C * Real.sqrt (Real.log d / p) * maxVec y
    b < 1 → ∀ δ : Fin k → Bool, 0 < (∏ i, if δ i then p else 1-p) →
      p⁻¹ * ‖∑ i, ((if δ i then 1 else 0 : ℝ)-p) • outer (y i) (y i)‖ ≤ b

theorem refute_claim_64 : ¬ claim_64 := by
  rintro ⟨C,_,h⟩
  let u : Fin 1 → ℝ := fun _ => 1
  have hu : outer u u = (1 : RMat 1 1) := by
    ext i j
    simp [outer,u,Matrix.one_apply,Subsingleton.elim i j]
  have a := h 1 1 (fun _ => u) (1/2) (by decide) (by decide) (by norm_num) (by norm_num)
    (by simp) (fun _ => true) (by norm_num)
  norm_num [hu,norm_smul,Real.norm_eq_abs,idNorm 1 (by decide)] at a

noncomputable def schattenList (s : Fin n → ℝ) (q : ℝ) : ℝ :=
  (∑ i, s i ^ q) ^ (q⁻¹)

lemma opSvd {X U V : RMat n n} {s : Fin n → ℝ} (hn : 0 < n)
    (hs : thinSVD X U V s) : ‖X‖ = ‖s‖ := by
  obtain ⟨hu,hv,_,rfl⟩ := hs
  have eq : Uᵀ * singularExpansion U V s * V = diagonal s := by
    unfold singularExpansion
    rw [← Matrix.mul_assoc Uᵀ, ← Matrix.mul_assoc Uᵀ,show Uᵀ * U = 1 from hu,
      Matrix.one_mul,Matrix.mul_assoc,show Vᵀ * V = 1 from hv,Matrix.mul_one]
  apply le_antisymm
  · unfold singularExpansion
    apply (Matrix.l2_opNorm_mul _ _).trans
    rw [realTransNorm,frameNorm hv hn,mul_one]
    apply (Matrix.l2_opNorm_mul _ _).trans
    rw [frameNorm hu hn,Matrix.l2_opNorm_diagonal,one_mul]
  · have a := Matrix.l2_opNorm_mul (Uᵀ * singularExpansion U V s) V
    rw [eq,Matrix.l2_opNorm_diagonal,frameNorm hv hn,mul_one] at a
    apply a.trans
    apply (Matrix.l2_opNorm_mul _ _).trans
    rw [realTransNorm,frameNorm hu hn,one_mul]

def claim_71 : Prop :=
  ∀ (n : ℕ) (X U V : RMat n n) (s : Fin n → ℝ) (q : ℝ), 0 < n →
    thinSVD X U V s → 1 ≤ q → Real.log n ≤ q →
    ‖X‖ ≤ schattenList s q ∧ schattenList s q ≤ Real.exp 1 * ‖X‖

theorem prove_claim_71 : claim_71 := by
  intro n X U V s q hn hs hq hl
  have h : 0 < q := by linarith
  have hpos : ∀ i, 0 ≤ s i := hs.2.2.1
  have hc : 0 ≤ ∑ i, (s i)^q := Finset.sum_nonneg fun i _ => Real.rpow_nonneg (hpos i) _
  have he : (schattenList s q)^q = ∑ i, (s i)^q := by
    rw [schattenList,← Real.rpow_mul hc,inv_mul_cancel₀ h.ne',Real.rpow_one]
  have hnn : 0 ≤ schattenList s q := Real.rpow_nonneg hc _
  rw [opSvd hn hs]
  constructor
  · rw [pi_norm_le_iff_of_nonneg hnn]
    intro i
    rw [Real.norm_eq_abs,abs_of_nonneg (hpos i),← Real.rpow_le_rpow_iff (hpos i) hnn h,he]
    exact Finset.single_le_sum (fun j _ => Real.rpow_nonneg (hpos j) q) (Finset.mem_univ i)
  · rw [← Real.rpow_le_rpow_iff hnn (by positivity) h,he,Real.mul_rpow (by positivity)
        (norm_nonneg _),Real.exp_one_rpow]
    have hn' : (n:ℝ) ≤ Real.exp q := by
      rw [← Real.log_le_iff_le_exp (by positivity : 0 < (n:ℝ))]
      exact hl
    calc
      _ ≤ ∑ _i : Fin n, ‖s‖ ^ q := by
        apply Finset.sum_le_sum
        intro i _
        have hi : ‖s i‖ ≤ ‖s‖ := norm_le_pi_norm s i
        rw [Real.norm_eq_abs,abs_of_nonneg (hpos i)] at hi
        exact Real.rpow_le_rpow (hpos i) hi h.le
      _ = (n:ℝ) * ‖s‖ ^ q := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hn' (by positivity)

abbrev Signs (r : ℕ) := Fin r → Bool
def flipVal (b : Bool) : ℝ := if b then 1 else -1
def signSum (w : Fin r → ℝ) (b : Signs r) : ℝ := ∑ i, flipVal (b i) * w i
noncomputable def signPr (P : Signs r → Prop) : ℝ := by
  classical
  exact (∑ b, if P b then (1:ℝ) else 0) / (2:ℝ)^r

lemma signsExp (w : Fin r → ℝ) (t : ℝ) :
    (∑ b : Signs r, Real.exp (t * signSum w b)) ≤
      2^r * Real.exp ((t^2 / 2) * ∑ i, (w i)^2) := by
  have h := Fintype.prod_sum (fun (i : Fin r) (b : Bool) => Real.exp (t * (flipVal b * w i)))
  simp only [signSum, Finset.mul_sum, Real.exp_sum,← h]
  rw [show (2:ℝ)^r = ∏ _i : Fin r, (2:ℝ) by simp,← Finset.prod_mul_distrib]
  apply Finset.prod_le_prod₀
  · exact fun _ _ => Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le
  intro i _
  have he := Real.cosh_le_exp_half_sq (t * w i)
  rw [Real.cosh_eq] at he
  rw [Fintype.sum_bool]
  simp only [flipVal, if_true, Bool.false_eq_true, if_false,one_mul,neg_one_mul,mul_neg]
  rw [show t ^ 2 / 2 * w i ^ 2 = (t * w i)^2 / 2 by ring]
  linarith

lemma signsTail (w : Fin r → ℝ) (x v : ℝ) (hx : 0 ≤ x) (hv : 0 < v)
    (hw : (∑ i, (w i)^2) ≤ v) :
    signPr (fun b => x ≤ |signSum w b|) ≤ 2 * Real.exp (-(x^2)/(2*v)) := by
  classical
  let t := x/v
  have ht : 0 ≤ t := by unfold t; positivity
  have hpoint (b : Signs r) :
      (if x ≤ |signSum w b| then (1:ℝ) else 0) * Real.exp (t*x) ≤
      Real.exp (t * signSum w b) + Real.exp (-t * signSum w b) := by
    split
    next h =>
      rw [one_mul]
      rcases le_abs.mp h with hp|hm
      · exact le_add_of_le_of_nonneg (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hp ht))
          (Real.exp_pos _).le
      · rw [neg_mul,← mul_neg]
        exact le_add_of_nonneg_of_le (Real.exp_pos _).le
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hm ht))
    · rw [zero_mul]
      positivity
  have he := Finset.sum_le_sum (s := Finset.univ) fun b _ => hpoint b
  rw [← Finset.sum_mul,Finset.sum_add_distrib] at he
  have hpm := add_le_add (signsExp w t) (signsExp w (-t))
  rw [neg_sq] at hpm
  have hex := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ t^2/2))
  have he2 := mul_le_mul_of_nonneg_left hex (by positivity : 0 ≤ (2:ℝ)^r)
  unfold signPr
  rw [div_le_iff₀ (by positivity : 0 < (2:ℝ)^r)]
  apply le_of_mul_le_mul_right _ (Real.exp_pos (t*x))
  apply (he.trans hpm).trans
  rw [show 2 * Real.exp (-(x^2)/(2*v)) * 2^r * Real.exp (t*x) =
    2 * (2^r * (Real.exp (-(x^2)/(2*v)) * Real.exp (t*x))) by ring,
    ← Real.exp_add,show -(x^2)/(2*v) + t*x = t^2/2 * v by unfold t; field_simp; ring]
  linarith

lemma signUnion {ι : Type} [Fintype ι] (P : ι → Signs r → Prop) :
    signPr (fun b => ∃ i, P i b) ≤ ∑ i, signPr (P i) := by
  classical
  unfold signPr
  rw [← Finset.sum_div,Finset.sum_comm (s := (Finset.univ : Finset ι))]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Finset.sum_le_sum
  intro b _
  split
  next h =>
    obtain ⟨i,hi⟩ := h
    apply le_trans _ (Finset.single_le_sum (f := fun i => if P i b then (1:ℝ) else 0)
      (fun j _ => by split <;> norm_num) (Finset.mem_univ i))
    simp [hi]
  · exact Finset.sum_nonneg fun _ _ => by split <;> norm_num

def signedEntry (U V : RMat n r) (b : Signs r) (i j : Fin n) : ℝ :=
  ∑ k, flipVal (b k) * U i k * V j k

noncomputable def signLevel (n r : ℕ) (u β : ℝ) : ℝ :=
  u * Real.sqrt (8*β*(r:ℝ)*Real.log n) / n

def claim_52 : Prop :=
  ∀ (n r : ℕ) (U V : RMat n r) (u β : ℝ), 0 < r → r ≤ n → frame U → frame V →
    0 < u → boundedEntries U u → boundedEntries V u → 0 < β →
    signPr (fun b => ∃ i j, signLevel n r u β ≤ |signedEntry U V b i j|) ≤
      2 * n^2 * (n:ℝ)^(-β)

lemma signLine {U V : RMat n r} {u β : ℝ} (hr : 0 < r) (hn : r ≤ n)
    (hu : 0 < u) (ha : boundedEntries U u) (hb : boundedEntries V u) (hp : 0 < β)
    (i j : Fin n) :
    signPr (fun b => signLevel n r u β ≤ |signedEntry U V b i j|) ≤ 2 * (n:ℝ)^(-β) := by
  have h : 0 < n := hr.trans_le hn
  have hl : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast h)
  let w : Fin r → ℝ := fun k => U i k * V j k
  let v : ℝ := r * (u / n)^2
  have hw : (∑ k, (w k)^2) ≤ v := by
    calc
      _ ≤ ∑ _k : Fin r, (u/n)^2 := by
        refine Finset.sum_le_sum fun k _ => ?_
        unfold w
        rw [mul_pow,sq (u / n)]
        exact mul_le_mul (ha i k) (hb j k) (sq_nonneg _) (by positivity)
      _ = v := by simp [v]
  have he : ∀ b, signedEntry U V b i j = signSum w b := by
    intro b
    simp only [signedEntry,signSum,w,mul_assoc]
  simp_rw [he]
  apply (signsTail w _ v (by unfold signLevel; positivity) (by unfold v; positivity) hw).trans
  rw [Real.rpow_def_of_pos (by positivity : 0 < (n:ℝ))]
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 2)
  apply Real.exp_le_exp.mpr
  have heq : -(signLevel n r u β ^ 2)/(2*v) = -4 * β * Real.log n := by
    unfold signLevel v
    rw [div_pow,mul_pow,Real.sq_sqrt (by positivity)]
    field_simp
    <;> ring
  rw [heq]
  nlinarith [mul_nonneg hp.le hl]

theorem prove_claim_52 : claim_52 := by
  intro n r U V u β hr hn _hu _hv hp ha hb hβ
  let P := fun ij : Fin n × Fin n => fun b : Signs r =>
    signLevel n r u β ≤ |signedEntry U V b ij.1 ij.2|
  have h := signUnion P
  rw [show (fun b => ∃ ij, P ij b) = (fun b => ∃ i j, signLevel n r u β ≤ |signedEntry U V b i j|) by
    funext b; simp [P]] at h
  apply h.trans
  calc
    _ ≤ ∑ _i : Fin n × Fin n, 2 * (n:ℝ)^(-β) :=
      Finset.sum_le_sum fun ij _ => signLine hr hn hp ha hb hβ ij.1 ij.2
    _ = _ := by simp; ring

def claim_3 : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
  ∀ (n r : ℕ) (U V : RMat n r) (u β : ℝ), 0 < r → r ≤ n → frame U → frame V →
    0 < u → boundedEntries U u → boundedEntries V u → 0 < β →
    1 - c * (n:ℝ)^(-β) ≤ signPr (fun b =>
      ∃ v : ℝ, 0 ≤ v ∧ v ≤ C * u * Real.sqrt ((β+2) * Real.log n) ∧
        ∀ i j, |signedEntry U V b i j| ≤ v * Real.sqrt ((r:ℝ) / (n*(n:ℝ))))

lemma signCover (P Q : Signs r → Prop) (hpq : ∀ b, P b ∨ Q b) :
    1 ≤ signPr P + signPr Q := by
  classical
  unfold signPr
  rw [← add_div, le_div_iff₀ (by positivity : 0 < (2:ℝ)^r),one_mul,← Finset.sum_add_distrib]
  calc
    _ = ∑ _b : Signs r, (1:ℝ) := by simp [Signs,Fintype.card_fun]
    _ ≤ _ := by
      refine Finset.sum_le_sum fun b _ => ?_
      rcases hpq b with h|h <;> simp only [h,if_true] <;> split <;> norm_num

theorem prove_claim_3 : claim_3 := by
  refine ⟨2,Real.sqrt 8,by norm_num,by positivity,?_⟩
  intro n r U V u β hr hn hu hv hp ha hb hβ
  have h : 0 < n := hr.trans_le hn
  have hl : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast h)
  have ht := prove_claim_52 n r U V u (β+2) hr hn hu hv hp ha hb (by positivity)
  rw [show -(β+2) = -β + (-((2:ℕ):ℝ)) by norm_num; ring,
      Real.rpow_add (by positivity : 0 < (n:ℝ)),Real.rpow_neg (by positivity : 0 ≤ (n:ℝ)) ((2:ℕ) : ℝ),
      Real.rpow_natCast] at ht
  rw [show 2 * (n:ℝ)^2 * ((n:ℝ)^(-β) * ((n:ℝ)^2)⁻¹) = 2 * (n:ℝ)^(-β) by field_simp] at ht
  rw [sub_le_iff_le_add']
  refine le_trans (signCover (fun b => ∃ i j, signLevel n r u (β+2) ≤ |signedEntry U V b i j|) _ ?_)
    (add_le_add_left ht _)
  intro b
  by_cases e : ∃ i j, signLevel n r u (β+2) ≤ |signedEntry U V b i j|
  · exact Or.inl e
  push Not at e
  refine Or.inr ⟨_,by positivity,le_rfl,?_⟩
  intro i j
  apply (e i j).le.trans
  apply le_of_eq
  unfold signLevel
  rw [show (8:ℝ) * (β+2) * r * Real.log n = 8 * ((β+2) * Real.log n) * r by ring,
      Real.sqrt_mul (by positivity),Real.sqrt_mul (by positivity),
      Real.sqrt_div (by positivity),← sq,Real.sqrt_sq (by positivity : 0 ≤ (n:ℝ))]
  ring

open MeasureTheory
abbrev Orth (n : ℕ) := ↥(unitary (RMat n n))
local instance orthMeas (a : ℕ) : MeasurableSpace (Orth a) := borel (Orth a)
local instance orthBorel (a : ℕ) : BorelSpace (Orth a) := ⟨rfl⟩
abbrev OP (m n : ℕ) := Orth m × Orth n

lemma orthGram (U : Orth n) : frame (U : RMat n n) := by
  simpa only [frame, Matrix.star_eq_conjTranspose,Matrix.conjTranspose_eq_transpose_of_trivial]
    using U.property.1

lemma orthDual (U : Orth n) : (U : RMat n n) * (U : RMat n n)ᵀ = 1 := by
  simpa only [Matrix.star_eq_conjTranspose,Matrix.conjTranspose_eq_transpose_of_trivial]
    using U.property.2

lemma orthCompact (hn : 0 < n) : CompactSpace (Orth n) := by
  apply isCompact_iff_compactSpace.mp
  apply Metric.isCompact_iff_isClosed_bounded.mpr
  refine ⟨isClosed_unitary, (show Bornology.IsBounded (Metric.closedBall (0 : RMat n n) 1) from Metric.isBounded_closedBall).subset ?_⟩
  intro U hU
  rw [Metric.mem_closedBall,dist_zero_right]
  exact (frameNorm (orthGram (n := n) ⟨U,hU⟩) hn).le

noncomputable def uniformOrth (n : ℕ) (hn : 0 < n) : Measure (Orth n) := by
  letI := orthCompact hn
  exact Measure.haarMeasure (⟨⟨Set.univ,isCompact_univ⟩,by simp⟩ :
    TopologicalSpace.PositiveCompacts (Orth n))

lemma uniformOrth_prob (hn : 0 < n) : IsProbabilityMeasure (uniformOrth n hn) := by
  letI := orthCompact hn
  exact ⟨Measure.haarMeasure_self (K₀ := (⟨⟨Set.univ,isCompact_univ⟩,by simp⟩ :
    TopologicalSpace.PositiveCompacts (Orth n)))⟩

def coupled (hm : 0 < m) (hn : 0 < n) (μ : Measure (OP m n)) : Prop :=
  IsProbabilityMeasure μ ∧
  μ.map Prod.fst = uniformOrth m hm ∧ μ.map Prod.snd = uniformOrth n hn

def firstCols (hr : r ≤ n) (U : Orth n) : RMat n r :=
  (U : RMat n n).submatrix id (Fin.castLE hr)

noncomputable def diagOrth (n : ℕ) (hn : 0 < n) : Measure (OP n n) :=
  (uniformOrth n hn).map (fun U => (U,U))

lemma diagCoupled (hn : 0 < n) : coupled hn hn (diagOrth n hn) := by
  letI := uniformOrth_prob hn
  have hm : Measurable (fun U : Orth n => (U,U)) := measurable_id.prodMk measurable_id
  unfold diagOrth
  refine ⟨⟨by rw [Measure.map_apply hm MeasurableSet.univ,Set.preimage_univ,measure_univ]⟩,?_,?_⟩
  · rw [Measure.map_map measurable_fst hm]
    exact Measure.map_id
  · rw [Measure.map_map measurable_snd hm]
    exact Measure.map_id

lemma diagExcluded (hn : 0 < n) (E : Set (OP n n)) (h : ∀ U, (U,U) ∉ E) :
    (diagOrth n hn).real E = 0 := by
  have hd : MeasurableSet {p : OP n n | p.1 ≠ p.2} :=
    (measurableSet_eq_fun measurable_fst measurable_snd).compl
  have hm : Measurable (fun U : Orth n => (U,U)) := measurable_id.prodMk measurable_id
  have hz : (diagOrth n hn) {p : OP n n | p.1 ≠ p.2} = 0 := by
    rw [diagOrth,Measure.map_apply hm hd]
    simp [Set.preimage]
  have hc : E ⊆ {p : OP n n | p.1 ≠ p.2} := by
    rintro ⟨x,y⟩ ha he
    change x = y at he
    subst y
    exact h x ha
  simp [Measure.real,measure_mono_null hc hz]

noncomputable def barRank (n r : ℕ) : ℝ := max (r:ℝ) (Real.log n)
def orthBounds (hr : r ≤ n) (C : ℝ) (Z : OP n n) : Prop :=
  let U := firstCols hr Z.1
  let V := firstCols hr Z.2
  (∀ i, rowE U i ≤ C * barRank n r / n) ∧
  (∀ i j, |(U * Vᵀ) i j| ≤ C * Real.log n * Real.sqrt (barRank n r) / n)

def claim_4 : Prop :=
  ∃ C c A B : ℝ, 0 < C ∧ 0 < c ∧ 0 < A ∧ 0 < B ∧
  ∀ (n r : ℕ) (hr : 0 < r) (h : r ≤ n) (μ : Measure (OP n n)),
    coupled (hr.trans_le h) (hr.trans_le h) μ →
    1 - c * (n:ℝ)^(-3:ℤ) * Real.log n ≤ μ.real {Z | orthBounds h C Z} ∧
    (A * Real.log n ^ 3 ≤ r →
       1 - c * (n:ℝ)^(-3:ℤ) * Real.log n ≤ μ.real {Z |
         ∀ i j, |(firstCols h Z.1 * (firstCols h Z.2)ᵀ) i j| ≤
           B * Real.sqrt (r * Real.log n) / n})

def claim_54 : Prop :=
  ∃ K c : ℝ, 0 < K ∧ 0 < c ∧
    ∀ β : ℝ, 0 < β → ∃ N : ℕ,
    ∀ (n r : ℕ) (hr : 0 < r) (h : r ≤ n) (μ : Measure (OP n n)),
      N ≤ n → coupled (hr.trans_le h) (hr.trans_le h) μ →
      1 - c * (n:ℝ)^(-β) ≤ μ.real {Z | orthBounds h (K*β) Z}

lemma chooseBadDim (C c : ℝ) (hp : 0 < C) (N : ℕ) :
    ∃ n : ℕ, 0 < n ∧ N ≤ n ∧ c < (n:ℝ) ∧
     C * Real.log n * Real.sqrt (barRank n n) / n < 1 := by
  obtain ⟨a,ha⟩ := exists_nat_gt (max (max (4*C) c) (max N (1:ℝ)))
  simp only [max_lt_iff] at ha
  have hu : (1:ℝ) < a := ha.2.2
  have hu' : (1:ℕ) < a := by exact_mod_cast hu
  have hap : (0:ℝ) < a := by linarith
  have ht : (a:ℝ) ≤ (a:ℝ)^4 := le_self_pow₀ hu.le (by decide)
  refine ⟨a^4,by positivity,?_,?_,?_⟩
  · exact_mod_cast (ha.2.1.le.trans ht)
  · push_cast
    exact ha.1.2.trans_le ht
  have hlog : Real.log ((a:ℝ)^4) ≤ 4*a := by
    rw [Real.log_pow]
    push_cast
    linarith [Real.log_le_sub_one_of_pos hap]
  have hln : Real.log ((a:ℝ)^4) < (a:ℝ)^4 :=
    lt_of_le_of_lt (Real.log_le_sub_one_of_pos (by positivity)) (by linarith)
  unfold barRank
  push_cast
  rw [max_eq_left hln.le,show Real.sqrt ((a:ℝ)^4) = (a:ℝ)^2 by
    rw [show (a:ℝ)^4 = ((a:ℝ)^2)^2 by ring,Real.sqrt_sq (sq_nonneg _)],
    div_lt_iff₀ (by positivity : (0:ℝ) < (a:ℝ)^4),one_mul]
  calc
    _ ≤ C * (4*a) * (a:ℝ)^2 := by gcongr
    _ = 4*C * (a:ℝ)^3 := by ring
    _ < (a:ℝ) * (a:ℝ)^3 := mul_lt_mul_of_pos_right ha.1.1 (by positivity)
    _ = _ := by ring

lemma diagFails (hn : 0 < n) {C : ℝ} (hC : C * Real.log n * Real.sqrt (barRank n n) / n < 1) :
    (diagOrth n hn).real {Z | orthBounds (le_refl n) C Z} = 0 := by
  apply diagExcluded
  intro U he
  let i : Fin n := ⟨0,hn⟩
  have h := he.2 i i
  have hu : firstCols (le_refl n) U = (U : RMat n n) := by ext a b; rfl
  simp only [hu,orthDual,Matrix.one_apply,if_true,abs_one] at h
  exact hC.not_ge h

theorem refute_claim_4 : ¬ claim_4 := by
  rintro ⟨C,c,A,B,hC,hc,_,_,h⟩
  obtain ⟨n,hn,_,hcn,hbad⟩ := chooseBadDim C c hC 1
  have ha := (h n n hn le_rfl (diagOrth n hn) (diagCoupled hn)).1
  rw [diagFails hn hbad] at ha
  have hl : Real.log n < n :=
    lt_of_le_of_lt (Real.log_le_sub_one_of_pos (by positivity)) (by linarith)
  have h1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hb : c * Real.log n < (n:ℝ)^3 := by
    calc
      _ < c * n := by gcongr
      _ < (n:ℝ)*n := by gcongr
      _ ≤ _ := by rw [← sq]; exact pow_le_pow_right₀ h1 (by decide)
  rw [show (n:ℝ)^(-3:ℤ) = ((n:ℝ)^3)⁻¹ by norm_num,mul_right_comm,← div_eq_mul_inv] at ha
  linarith [(div_lt_one (by positivity : (0:ℝ) < (n:ℝ)^3)).mpr hb]

theorem refute_claim_54 : ¬ claim_54 := by
  rintro ⟨K,c,hK,hc,h⟩
  obtain ⟨N,hN⟩ := h 1 (by norm_num)
  obtain ⟨n,hn,hNn,hcn,hbad⟩ := chooseBadDim K c hK N
  have ha := hN n n hn le_rfl (diagOrth n hn) hNn (diagCoupled hn)
  rw [mul_one,diagFails hn hbad, Real.rpow_neg (by positivity),Real.rpow_one,← div_eq_mul_inv] at ha
  linarith [(div_lt_one (by positivity : (0:ℝ) < n)).mpr hcn]

abbrev Model (m n r : ℕ) := OP m n × (Fin r → ℝ)

def randomModel (hm : 0 < m) (hn : 0 < n) (μ : Measure (Model m n r)) : Prop :=
  IsProbabilityMeasure μ ∧ coupled hm hn (μ.map Prod.fst) ∧
    μ.real {Z | ∀ i, 0 < Z.2 i} = 1

def randomMatrix (hm : r ≤ m) (hn : r ≤ n) (Z : Model m n r) : RMat m n :=
  singularExpansion (firstCols hm Z.1.1) (firstCols hn Z.1.2) Z.2

noncomputable def averagedRecovery (hm : r ≤ m) (hn : r ≤ n) (k : ℕ)
    (μ : Measure (Model m n r)) (R : Edges m n → RMat m n → Prop) : ℝ :=
  (∑ S ∈ univ.powersetCard k, μ.real {Z | R S (randomMatrix hm hn Z)}) /
    (((m*n).choose k : ℕ):ℝ)

def genericBudget (C : ℝ) (d r k : ℕ) : Prop :=
    C * (d:ℝ)^(5/4:ℝ) * r * Real.log d ≤ k ∨
    ((r:ℝ) ≤ (d:ℝ)^(1/5:ℝ) ∧ C * (d:ℝ)^(6/5:ℝ) * r * Real.log d ≤ k)

def genericGuarantee (C c : ℝ) (R : ∀ m n, Edges m n → RMat m n → Prop) : Prop :=
  ∀ (m n r k : ℕ) (hr : 0 < r) (hm : r ≤ m) (hn : r ≤ n) (μ : Measure (Model m n r)),
    randomModel (hr.trans_le hm) (hr.trans_le hn) μ → k ≤ m*n →
    genericBudget C (max m n) r k →
    1 - c * ((max m n:ℕ):ℝ)^(-3:ℤ) ≤ averagedRecovery hm hn k μ (R m n)

def claim_1 : Prop :=
  ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ genericGuarantee C c (fun _ _ => recovered)

def claim_36 : Prop :=
  ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ genericGuarantee C c (fun _ _ S X =>
    rankRecovered S X ∧ recovered S X)

def incohBudget (C u v β : ℝ) (d r k : ℕ) : Prop :=
  C * max (v^2) (max (Real.sqrt u * v) (u * (d:ℝ)^(1/4:ℝ))) *
    d * r * (β * Real.log d) ≤ k ∨
  ((r:ℝ) ≤ u⁻¹ * (d:ℝ)^(1/5:ℝ) ∧ C * u * (d:ℝ)^(6/5:ℝ) * r * (β * Real.log d) ≤ k)

def claim_2 : Prop :=
  ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
  ∀ (m n r k : ℕ) (U : RMat m r) (V : RMat n r) (s : Fin r → ℝ) (u v β : ℝ),
    0 < r → r ≤ m → r ≤ n → frame U → frame V → (∀ i, 0 < s i) →
    0 < u → 0 < v → aZero U V u → aOne U V v → 2 < β → k ≤ m*n →
    incohBudget C u v β (max m n) r k →
    1 - c * ((max m n:ℕ):ℝ)^(-β) ≤
      subsetPr m n k (fun S => recovered S (singularExpansion U V s))

def claim_41 : Prop :=
  (∃ A B : ℝ, 0 < A ∧ 0 < B ∧
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ (n r : ℕ) (hr : 0 < r) (h : r ≤ n) (μ : Measure (OP n n)),
      N ≤ n → Real.log n < r → coupled (hr.trans_le h) (hr.trans_le h) μ →
      1 - ε ≤ μ.real {Z | aZero (firstCols h Z.1) (firstCols h Z.2) A ∧
        aOne (firstCols h Z.1) (firstCols h Z.2) (B * Real.log n)}) ∧
  (∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ (n r k : ℕ) (hr : 0 < r) (h : r ≤ n) (μ : Measure (Model n n r)),
    Real.log n < r → randomModel (hr.trans_le h) (hr.trans_le h) μ → k ≤ n*n →
    genericBudget C n r k → 1 - c * (n:ℝ)^(-3:ℤ) ≤ averagedRecovery h h k μ recovered)

theorem refute_claim_41 : ¬ claim_41 := by
  rintro ⟨⟨A,B,hA,hB,h⟩,_⟩
  obtain ⟨N,hN⟩ := h (1/2) (by norm_num)
  obtain ⟨n,hn,hNn,_,hbad⟩ := chooseBadDim B 1 hB N
  have hl : Real.log n < n :=
    lt_of_le_of_lt (Real.log_le_sub_one_of_pos (by positivity)) (by linarith)
  have ha := hN n n hn le_rfl (diagOrth n hn) hNn hl (diagCoupled hn)
  let i : Fin n := ⟨0,hn⟩
  have hz := diagExcluded hn {Z | aZero (firstCols (le_refl n) Z.1) (firstCols (le_refl n) Z.2) A ∧
        aOne (firstCols (le_refl n) Z.1) (firstCols (le_refl n) Z.2) (B * Real.log n)}
  rw [hz] at ha
  · norm_num at ha
  · intro U he
    have h1 := he.2 i i
    have hu : firstCols (le_refl n) U = (U : RMat n n) := by ext a b; rfl
    simp only [hu,orthDual,Matrix.one_apply,if_true,abs_one] at h1
    rw [Real.sqrt_div (by positivity),← sq,Real.sqrt_sq (by positivity : (0:ℝ) ≤ n),← mul_div_assoc] at h1
    rw [barRank,max_eq_left hl.le] at hbad
    exact hbad.not_ge h1

def claim_43 : Prop :=
  ∀ B : ℝ, 0 < B → ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
  ∀ (n r k : ℕ) (U V : RMat n r) (s : Fin r → ℝ) (u : ℝ),
    0 < r → r ≤ n → frame U → frame V → (∀ i, 0 < s i) →
    0 < u → u ≤ B → boundedEntries U u → boundedEntries V u →
    (r:ℝ) ≤ u⁻¹ * (n:ℝ)^(1/5:ℝ) → k ≤ n*n →
    C * (n:ℝ)^(6/5:ℝ)*r*Real.log n ≤ k →
    1 - c * (n:ℝ)^(-3:ℤ) ≤ subsetPr n n k (fun S => recovered S (singularExpansion U V s))

def basisValue (F G X : RMat n n) (i j : Fin n) : ℝ :=
  ∑ a, ∑ b, F i a * X a b * G j b

def basisRecovery (F G M : RMat n n) (S : Edges n n) : Prop :=
  ∀ X : RMat n n, (∀ i j, (i,j) ∈ S → basisValue F G X i j = basisValue F G M i j) →
     (nuc X ≤ nuc M ∨ X.rank ≤ M.rank) → X = M

def claim_45 : Prop :=
  (∀ (n : ℕ) (F G X : RMat n n), frame F → frame G →
    ∀ i j, basisValue F G X i j = (F * X * Gᵀ) i j) ∧
  (∃ C c : ℝ, 0 < C ∧ 0 < c ∧
  ∀ (n r k : ℕ) (F G M : RMat n n) (U V : RMat n r) (s : Fin r → ℝ) (u v β : ℝ),
    frame F → frame G → 0 < r → r ≤ n → frame U → frame V → (∀ i, 0 < s i) →
    F * M * Gᵀ = singularExpansion U V s →
    0 < u → 0 < v → aZero U V u → aOne U V v → 2 < β → k ≤ n*n →
    incohBudget C u v β n r k →
    1 - c * (n:ℝ)^(-β) ≤ subsetPr n n k (basisRecovery F G M))

open MeasureTheory

def chiLaw (d : ℕ) (μ : Measure ℝ) : Prop :=
  IsProbabilityMeasure μ ∧ μ.real (Set.Ici 0) = 1 ∧
  ∀ z : ℝ, z < 1/2 →
    Integrable (fun y => Real.exp (z*y)) μ ∧
    (∫ y, Real.exp (z*y) ∂μ) = Real.exp (-(d:ℝ)/2 * Real.log (1-2*z))

lemma chiMark {d : ℕ} {μ : Measure ℝ} (h : chiLaw d μ) (z a : ℝ)
    (hz : z < 1/2) (E : Set ℝ) (he : ∀ y ∈ E, z*a ≤ z*y) :
    μ.real E ≤ Real.exp (-(d:ℝ)/2 * Real.log (1-2*z) - z*a) := by
  letI := h.1
  obtain ⟨hi,hg⟩ := h.2.2 z hz
  rw [Real.exp_sub,le_div_iff₀ (Real.exp_pos _),mul_comm,← hg]
  have hsub : E ⊆ {y : ℝ | Real.exp (z*a) ≤ Real.exp (z*y)} :=
    fun y hy => Real.exp_le_exp.mpr (he y hy)
  apply (mul_le_mul_of_nonneg_left (measureReal_mono hsub (μ := μ)) (Real.exp_pos (z*a)).le).trans
  exact mul_meas_ge_le_integral_of_nonneg
    (Filter.Eventually.of_forall fun y => (Real.exp_pos (z*y)).le) hi _

lemma chiScaled {d : ℕ} {μ : Measure ℝ} (h : chiLaw d μ) {x : ℝ} (hx : 0 < x) :
    μ.real {y | d * (1 + x + x^2/2) ≤ y} ≤ Real.exp (-(d:ℝ)*x^2/4) ∧
    μ.real {y | y ≤ d * (1-x)} ≤ Real.exp (-(d:ℝ)*x^2/4) := by
  let B := 1+x+x^2/2
  have hb : 1 < B := by unfold B; nlinarith
  have hp : 0 < B := by linarith
  constructor
  · let z := (1-B⁻¹)/2
    have hz : z < 1/2 := by unfold z; linarith [inv_pos.mpr hp]
    have hzp : 0 < z := by unfold z; linarith [inv_lt_one_of_one_lt₀ hb]
    apply (chiMark h z (d*B) hz _ (fun y hy => mul_le_mul_of_nonneg_left hy hzp.le)).trans
    apply Real.exp_le_exp.mpr
    have hbx : Real.log B ≤ x := by
      apply (Real.log_le_iff_le_exp hp).mpr
      have h0 := Real.sum_le_exp_of_nonneg hx.le 3
      norm_num [Finset.sum_range_succ,Nat.factorial] at h0
      exact h0
    rw [show 1-2*z = B⁻¹ by unfold z; ring,Real.log_inv,
      show z*(d*B) = d*(B-1)/2 by unfold z; field_simp <;> ring]
    have hu := mul_le_mul_of_nonneg_left hbx (Nat.cast_nonneg (α := ℝ) d)
    unfold B at *
    linarith
  · apply (chiMark h (-x/2) (d*(1-x)) (by linarith) _ (fun y hy =>
      mul_le_mul_of_nonpos_left hy (by linarith))).trans
    apply Real.exp_le_exp.mpr
    rw [show 1-2*(-x/2) = 1+x by ring]
    have hlog : x - x^2/2 ≤ Real.log (1+x) := by
      apply le_trans _ (Real.le_log_one_add_of_nonneg hx.le)
      rw [le_div_iff₀ (by positivity : 0 < x+2)]
      nlinarith [show 0 ≤ x^3 by positivity]
    linarith [mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg (α := ℝ) d)]

def claim_5 : Prop :=
  ∀ (d : ℕ) (μ : Measure ℝ), 0 < d → chiLaw d μ → ∀ t : ℝ, 0 < t →
    μ.real {y | t * Real.sqrt (2*d) + t^2 ≤ y - d} ≤ Real.exp (-t^2/2) ∧
    μ.real {y | y - d ≤ -t * Real.sqrt (2*d)} ≤ Real.exp (-t^2/2)

theorem prove_claim_5 : claim_5 := by
  intro d μ hd h t ht
  let x := t * Real.sqrt (2*d) / d
  have hx : 0 < x := by unfold x; positivity
  have ha : (d:ℝ)*x = t*Real.sqrt (2*d) := by unfold x; field_simp
  have hb : (d:ℝ)*x^2 = 2*t^2 := by
    unfold x
    rw [div_pow,mul_pow,Real.sq_sqrt (by positivity)]
    field_simp
  have hs := chiScaled h hx
  rw [show -(d:ℝ)*x^2/4 = -t^2/2 by linarith] at hs
  letI := h.1
  constructor
  · apply le_trans _ hs.1
    refine measureReal_mono ?_
    intro y hy
    simp only [Set.mem_setOf_eq] at hy ⊢
    linarith
  · apply le_trans _ hs.2
    refine measureReal_mono ?_
    intro y hy
    simp only [Set.mem_setOf_eq] at hy ⊢
    linarith

def claim_55 : Prop :=
  ∀ (d : ℕ) (μ : Measure ℝ), 0 < d → chiLaw d μ → ∀ ε : ℝ, 0 < ε → ε < 1 →
    μ.real {y | d * (1-ε)⁻¹ ≤ y} ≤ Real.exp (-ε^2*d/4) ∧
    μ.real {y | y ≤ d * (1-ε)} ≤ Real.exp (-ε^2*d/4)

theorem prove_claim_55 : claim_55 := by
  intro d μ hd h ε hε hu
  letI := h.1
  rw [show -ε^2*d/4 = -(d:ℝ)*ε^2/4 by ring]
  have hs := chiScaled h hε
  refine ⟨le_trans (measureReal_mono ?_) hs.1,hs.2⟩
  intro y hy
  simp only [Set.mem_setOf_eq] at hy ⊢
  apply le_trans _ hy
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg d)
  rw [← one_div,le_div_iff₀ (by linarith : 0 < 1-ε)]
  nlinarith [show 0 ≤ ε^3 by positivity]

def sampled (S : Rows m n) (X : RMat m n) : RMat m n :=
  Matrix.of fun i j => if j ∈ S i then X i j else 0

def asEdges (S : Rows m n) : Edges m n :=
  univ.filter fun ij => ij.2 ∈ S ij.1

def claim_10 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (a b r m : ℕ) (U : RMat a r) (V : RMat b r) (u β : ℝ),
    0 < r → r ≤ a → r ≤ b → frame U → frame V → 0 < u → aZero U V u →
    0 < m → m ≤ a*b → 1 < β →
    let n : ℝ := max a b
    let p := (m:ℝ) / (a * (b:ℝ))
    C * Real.sqrt (u * n * r * Real.log n / m) ≤ 1/2 →
    1 - 3 * n^(-β) ≤ gridPr p (fun S : Rows a b => ∀ X : RMat a b,
      frob (sampled S (tangentProj U V X)) ≤ Real.sqrt (3*p/2) * frob (tangentProj U V X))

lemma fullMassUpper {p : ℝ} (hp : 0 < p) (hu : p ≤ 1) (P : Rows m n → Prop)
    (h : ¬ P (fun _ => univ)) :
    gridPr p P ≤ 1 - gridMass p (fun _ : Fin m => (univ : Finset (Fin n))) := by
  classical
  let T : Rows m n := fun _ => univ
  rw [le_sub_iff_add_le,← totalGridMass m n p]
  have hf : (∑ S : Rows m n, if S = T then gridMass p S else 0) = gridMass p T := by simp
  unfold gridPr gridMean
  change (∑ S, gridMass p S * (if P S then (1:ℝ) else 0)) + gridMass p T ≤ _
  rw [← hf, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro S _
  by_cases e : S = T
  · subst S
    simp only [T,h,if_false,if_true,mul_zero,zero_add,le_refl]
  · by_cases he : P S
    · simp [he,e]
    · simpa [he,e] using gridProbNonneg hp.le hu S

lemma chooseBeta {n q : ℝ} (hn : 1 < n) (hq : 0 < q) :
    ∃ β : ℝ, 1 < β ∧ 3*n^(-β) < q := by
  have hl := Real.log_pos hn
  let β := max 2 (1 - Real.log (q/3) / Real.log n)
  have hβ : 1 - Real.log (q/3) / Real.log n ≤ β := le_max_right _ _
  refine ⟨β,lt_of_lt_of_le (by norm_num : (1:ℝ) < 2) (le_max_left _ _),?_⟩
  rw [mul_comm,← lt_div_iff₀ (by norm_num : (0:ℝ) < 3),
    Real.rpow_def_of_pos (by linarith : 0 < n), ← Real.lt_log_iff_exp_lt (by positivity : 0 < q/3)]
  have hs := mul_le_mul_of_nonneg_right hβ hl.le
  rw [sub_mul,div_mul_cancel₀ _ hl.ne'] at hs
  linarith

lemma getSmallSample (C : ℝ) (hc : 0 < C) :
    ∃ n k : ℕ, 1 < n ∧ 0 < k ∧ k ≤ n*n ∧
      (k:ℝ)/(n*(n:ℝ)) < 2/3 ∧ C * Real.sqrt (n * Real.log n / k) ≤ 1/2 := by
  obtain ⟨a,ha⟩ := exists_nat_gt (max 2 (16*C^2))
  rw [max_lt_iff] at ha
  have ha' : 2 < a := by exact_mod_cast ha.1
  have hs : 0 < a := by omega
  have hr : 0 < (a:ℝ) := by positivity
  have h1 : (1:ℕ) < a^4 := one_lt_pow₀ (by omega) (by decide)
  refine ⟨a^4,a^3 * a^4,h1,by positivity,
    Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hs (by decide)),?_,?_⟩
  · push_cast
    rw [show ((a:ℝ)^3*(a:ℝ)^4) / ((a:ℝ)^4 * (a:ℝ)^4) = 1/a by field_simp,
      div_lt_iff₀ hr]
    linarith
  · have hl : Real.log ((a:ℝ)^4) ≤ 4*a := by
      rw [Real.log_pow]
      push_cast
      linarith [Real.log_le_sub_one_of_pos hr]
    have hn : 0 ≤ Real.log ((a:ℝ)^4) := Real.log_nonneg (by exact_mod_cast h1.le)
    push_cast
    apply le_of_sq_le_sq _ (by norm_num)
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    have hca : 16*C^2 ≤ (a:ℝ)^2 := ha.2.le.trans (le_self_pow₀ (by linarith [ha.1]) (by decide))
    have hb : 4 * C^2 * Real.log ((a:ℝ)^4) ≤ (a:ℝ)^3 := by
      calc
        _ ≤ 4*C^2*(4*a) := by gcongr
        _ = 16*C^2*a := by ring
        _ ≤ (a:ℝ)^2 * a := by gcongr
        _ = _ := by ring
    field_simp
    linarith

lemma noFullSample (hn : 0 < n) {p : ℝ} (hp : 0 < p) (hs : p < 2/3) :
    ¬ (∀ X : RMat n n,
      frob (sampled (fun _ => univ) (tangentProj (uniformVec n) (uniformVec n) X)) ≤
        Real.sqrt (3*p/2) * frob (tangentProj (uniformVec n) (uniformVec n) X)) := by
  intro h
  let U := uniformVec n
  let X := U * Uᵀ
  let i : Fin n := ⟨0,hn⟩
  have hx : X ≠ 0 := by
    intro he
    have h0 : X i i = 0 := by rw [he]; rfl
    rw [show X = uniformVec n * (uniformVec n)ᵀ from rfl,flatEntry] at h0
    exact (by positivity : (n:ℝ)⁻¹ ≠ 0) h0
  have ht : tangent U U X := ⟨Uᵀ,0,by simp [X]⟩
  have hm := h X
  rw [tangentFixed (uniformFrame hn) (uniformFrame hn) ht,
    show sampled (fun _ => univ) X = X by ext; simp [sampled]] at hm
  have hpos : 0 < frob X := Real.sqrt_pos.mpr (energyPositive hx)
  have hl : Real.sqrt (3*p/2) < 1 := by
    apply (Real.sqrt_lt (by positivity) (by norm_num : (0:ℝ) ≤ 1)).mpr
    linarith
  exact (mul_lt_of_lt_one_left hpos hl).not_ge hm

theorem refute_claim_10 : ¬ claim_10 := by
  rintro ⟨C,hc,h⟩
  obtain ⟨n,k,hn,hk,hl,hp,hb⟩ := getSmallSample C hc
  have hn0 : 0 < n := by omega
  let p := (k:ℝ)/(n*(n:ℝ))
  have hp0 : 0 < p := by unfold p; positivity
  have hu : p ≤ 1 := le_trans hp.le (by norm_num)
  let T : Rows n n := fun _ => univ
  have hm : 0 < gridMass p T := by
    simp [gridMass,rowMass,T]
    all_goals positivity
  obtain ⟨β,hβ,he⟩ := chooseBeta (show (1:ℝ) < n by exact_mod_cast hn) hm
  have h0 : ∀ i, rowE (uniformVec n) i ≤ 1 * 1 / (n:ℝ) := by
    intro i
    rw [← rowDiag,proj,flatEntry]
    simp [one_div]
  have ha := h n n 1 k (uniformVec n) (uniformVec n) 1 β (by decide) hn0 hn0
    (uniformFrame hn0) (uniformFrame hn0) (by norm_num) (by simpa [aZero] using And.intro h0 h0)
    hk hl hβ (by simpa using hb)
  simp only [max_self] at ha
  have hf := ha.trans (fullMassUpper hp0 hu _ (noFullSample hn0 hp0 hp))
  exact (sub_le_sub_iff_left 1 |>.mp hf).not_gt he

noncomputable def gridRate (a b m : ℕ) : ℝ := (m:ℝ)/(a * (b:ℝ))
def sampleOK (U : RMat m r) (V : RMat n r) (k : ℕ) (u : ℝ) : Prop :=
  0 < r ∧ r ≤ m ∧ r ≤ n ∧ frame U ∧ frame V ∧ 0 < u ∧ aZero U V u ∧ 0 < k ∧ k ≤ m*n
noncomputable def devOp (U : RMat m r) (V : RMat n r) (p : ℝ) (S : Rows m n)
    (X : RMat m n) : RMat m n :=
  tangentProj U V (sampled S (tangentProj U V X)) - p • tangentProj U V X
noncomputable def hsOp (L : RMat m n → RMat m n) : ℝ :=
  sSup {y | ∃ X : RMat m n, frob X ≤ 1 ∧ y = frob (L X)}
noncomputable def radSize (u : ℝ) (d r k : ℕ) (β : ℝ) : ℝ :=
  Real.sqrt (u * d * r * (β * Real.log d) / k)
def nearIsometry (C : ℝ) : Prop :=
  ∀ (a b r m : ℕ) (U : RMat a r) (V : RMat b r) (u β : ℝ),
    sampleOK U V m u → 1 < β →
    let d := max a b
    let p := gridRate a b m
    C * radSize u d r m β < 1 →
      1 - 3*(d:ℝ)^(-β) ≤ gridPr p (fun S =>
        p⁻¹ * hsOp (devOp U V p S) ≤ C * radSize u d r m β)

def claim_8 : Prop := ∃ C : ℝ, 0 < C ∧ nearIsometry C

def xi (p : ℝ) (S : Rows m n) (i : Fin m) (j : Fin n) : ℝ :=
  (if j ∈ S i then 1 else 0) - p
def tensorDev (U : RMat m r) (V : RMat n r) (p : ℝ) (S : Rows m n) (X : RMat m n) : RMat m n :=
  ∑ i, ∑ j, (xi p S i j * pairing (tangentProj U V (unitEntry i j)) X) •
    tangentProj U V (unitEntry i j)

def claim_9 : Prop :=
  ∃ C γ : ℝ, 0 < C ∧ 0 < γ ∧
  ∀ (a b r m : ℕ) (U : RMat a r) (V : RMat b r) (u : ℝ),
    0 < r → r ≤ a → r ≤ b → frame U → frame V → 0 < u → 0 < m → m ≤ a*b →
    let n := max a b
    let p := gridRate a b m
    let Z := fun S => p⁻¹ * hsOp (tensorDev U V p S)
    let EZ := gridMean p Z
    let L := radSize u n r m 1
    (∀ i j, energy (tangentProj U V (unitEntry i j)) ≤ 2*u*r/n) →
    (∀ S, Z S = p⁻¹ * hsOp (devOp U V p S)) ∧
    (C*L < 1 → EZ ≤ C*L) ∧
    (EZ ≤ 1 → ∀ t : ℝ, 0 < t →
      gridPr p (fun S => t * L < |Z S - EZ|) ≤
        3 * Real.exp (-γ * min (t^2 * Real.log n)
          (t * Real.sqrt (m * Real.log n / (u*n*r)))))

noncomputable def hOperator (U : RMat m r) (V : RMat n r) (p : ℝ) (S : Rows m n)
    (X : RMat m n) : RMat m n :=
  tangentProj U V X - p⁻¹ • tangentProj U V (sampled S (tangentProj U V X))
noncomputable def hPower (U : RMat m r) (V : RMat n r) (p : ℝ) (S : Rows m n) (j : ℕ) :
    RMat m n := (hOperator U V p S)^[j] (U * Vᵀ)
noncomputable def leftOver (U : RMat m r) (V : RMat n r) (p : ℝ) (S : Rows m n)
    (X : RMat m n) : ℝ :=
  p⁻¹ * ‖perpProj U V (sampled S (tangentProj U V X))‖
noncomputable def levelProb (U : RMat m r) (V : RMat n r) (p : ℝ) (j : ℕ) (z : ℝ) : ℝ :=
  gridPr p (fun S => leftOver U V p S (hPower U V p S j) ≤ z)

def claim_11 : Prop :=
  ∃ C : ℝ, 0 < C ∧
  ∀ (β t : ℝ), 2 ≤ β → 1 ≤ t →
  ∀ (a b r m : ℕ) (U : RMat a r) (V : RMat b r) (u v : ℝ),
    sampleOK U V m u → 0 < v → aOne U V v →
    let n := max a b
    t * v^2 * n * r * β * Real.log n ≤ m →
    1 - (n:ℝ)^(-β) ≤ levelProb U V (gridRate a b m) 0 (C * t^(-(1/2):ℝ))

def claim_12 : Prop :=
  ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
  ∀ (β t : ℝ), 2 ≤ β → 1 ≤ t →
  ∀ (a b r m : ℕ) (U : RMat a r) (V : RMat b r) (u v : ℝ),
    sampleOK U V m u → 0 < v → aOne U V v →
    let n := max a b
    t * v * max (Real.sqrt u) v * n * r * β * Real.log n ≤ m →
    1 - c * (n:ℝ)^(-β) ≤ levelProb U V (gridRate a b m) 1 (C * t^(-(1):ℝ))

def claim_13 : Prop :=
  ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
  ∀ (β t : ℝ), 2 ≤ β → 1 ≤ t →
  ∀ (a b r m : ℕ) (U : RMat a r) (V : RMat b r) (u : ℝ),
    sampleOK U V m u →
    let n := max a b
    t * u^(4/3:ℝ) * n * (r:ℝ)^(4/3:ℝ) * β * Real.log n ≤ m →
    1 - c * (n:ℝ)^(-β) ≤ levelProb U V (gridRate a b m) 2 (C * t^(-(3/2):ℝ))

def claim_14 : Prop :=
  ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
  ∀ (β t : ℝ), 2 ≤ β → 1 ≤ t →
  ∀ (a b r m : ℕ) (U : RMat a r) (V : RMat b r) (u : ℝ),
    sampleOK U V m u →
    let n := max a b
    t * u^2 * n * (r:ℝ)^2 * β * Real.log n ≤ m →
    1 - c * (n:ℝ)^(-β) ≤ levelProb U V (gridRate a b m) 3 (C * t^(-(1/2):ℝ))

def claim_15 : Prop :=
  ∃ CR : ℝ, 0 < CR ∧ nearIsometry CR ∧ ∀ k₀ : ℕ, 0 < k₀ → ∃ C : ℝ, 0 < C ∧
  ∀ (a b r m : ℕ) (U : RMat a r) (V : RMat b r) (u β : ℝ),
    sampleOK U V m u → 1 < β →
    let n := max a b
    let p := gridRate a b m
    (2*CR)^2 * u * n * r * β * Real.log n ≤ m →
    1 - (n:ℝ)^(-β) ≤ gridPr p (fun S => ∃ X : RMat a b,
      HasSum (fun j : ℕ => hPower U V p S (k₀+j)) X ∧
      leftOver U V p S X ≤ C * Real.sqrt ((n:ℝ)^2 * r / m) *
        (u * n * r * β * Real.log n / m)^((k₀:ℝ)/2))

def claim_56 : Prop :=
  ∀ (n r : ℕ) (hn : 0 < n) (h : r ≤ n), 0 < r → 4 * Real.log n ≤ r →
    (uniformOrth n hn).real {U | ∃ i, 16 * Real.sqrt (r*Real.log n) / n ≤
      rowE (firstCols h U) i - (r:ℝ)/n} ≤ 2 * (n:ℝ)^(-3:ℤ)

def claim_62 : Prop :=
  ∀ (a b m : ℕ) (M : RMat a b), 0 < a → 0 < b → m ≤ a*b →
    subsetPr a b m (fun S => ¬ recovered S M) ≤
      2 * gridPr (gridRate a b m) (fun S => ¬ recovered (asEdges S) M)

def claim_74 : Prop :=
  ∀ (n r : ℕ) (X : RMat n n) (S : Edges n n), 0 < r → r ≤ n → X.rank = r →
    S.card < r * (2*n-r) →
    Set.Infinite {Y : RMat n n | Y.rank = r ∧ agrees S Y X}

noncomputable def psdRootSchatten (A : RMat n n) (h : A.PosSemidef) (q : ℝ) : ℝ :=
  schattenList (fun i => Real.sqrt (h.isHermitian.eigenvalues i)) q
noncomputable def matrixSchatten (A : RMat m n) (q : ℝ) : ℝ :=
  psdRootSchatten _ (Matrix.posSemidef_conjTranspose_mul_self A) q
noncomputable def khRight (X : Fin r → RMat m n) (q : ℝ) : ℝ :=
  psdRootSchatten (∑ i, (X i)ᴴ * X i)
    (Matrix.posSemidef_sum univ (fun i _ => Matrix.posSemidef_conjTranspose_mul_self (X i))) q
noncomputable def khLeft (X : Fin r → RMat m n) (q : ℝ) : ℝ :=
  psdRootSchatten (∑ i, X i * (X i)ᴴ)
    (Matrix.posSemidef_sum univ (fun i _ => Matrix.posSemidef_self_mul_conjTranspose (X i))) q

def claim_16 : Prop :=
  ∀ (m n r : ℕ) (X : Fin r → RMat m n) (q : ℝ), 0 < m → 0 < n → 0 < r → 2 ≤ q →
    let series := fun b : Signs r => ∑ i, flipVal (b i) • X i
    ((∑ b : Signs r, (matrixSchatten (series b) q)^q)/(2:ℝ)^r)^(q⁻¹) ≤
      (2:ℝ)^(-(1/4):ℝ) * Real.sqrt (Real.pi / Real.exp 1) * Real.sqrt q *
        max (khRight X q) (khLeft X q)

def claim_18 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (n m : ℕ) (X : RMat n n) (β : ℝ),
    0 < n → 0 < m → m ≤ n*n → 2 < β →
    let p := gridRate n n m
    β * Real.log n ≤ n*p →
    1 - (n:ℝ)^(-β) ≤ gridPr p (fun S => p⁻¹ * ‖sampled S X - p • X‖ ≤
      C * Real.sqrt (β * n * Real.log n / p) * maxAbs X)

def indepCoords {E : Type} [MeasurableSpace E] (μ : Measure (Fin n → E)) : Prop :=
  IsProbabilityMeasure μ ∧
    ∀ A : Fin n → Set E, (∀ i, MeasurableSet (A i)) →
      μ {z | ∀ i, z i ∈ A i} = ∏ i, μ {z | z i ∈ A i}

def bilOff {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (X : Fin n → Fin n → E) (x y : Fin n → ℝ) : E :=
  ∑ i, ∑ j, if i = j then 0 else (x i * y j) • X i j

def claim_20 : Prop :=
  ∃ C : ℝ, 0 < C ∧
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (n : ℕ) (X : Fin n → Fin n → E) (μ : Measure (Fin n → ℝ)),
    0 < n → indepCoords μ → ∀ t : ℝ, 0 < t →
    μ.real {z | t ≤ ‖bilOff X z z‖} ≤
      C * (μ.prod μ).real {z | t/C < ‖bilOff X z.1 z.2‖}

noncomputable def classSum {E : Type} (F : Set (E → ℝ)) (z : Fin n → E) : ℝ :=
  sSup ((fun f => ∑ i, f (z i)) '' F)
noncomputable def classVariance {E : Type} [MeasurableSpace E] (F : Set (E → ℝ))
    (μ : Measure (Fin n → E)) : ℝ :=
  sSup ((fun f => ∑ i, ∫ z, (f (z i))^2 ∂μ) '' F)

def claim_28 : Prop :=
  ∃ K : ℝ, 0 < K ∧
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] (n : ℕ) (μ : Measure (Fin n → E))
    (F : Set (E → ℝ)) (B : ℝ), 0 < n → indepCoords μ → F.Nonempty → F.Countable →
    (∀ f ∈ F, -f ∈ F) → 0 ≤ B →
    (∀ f ∈ F, Measurable f ∧ (∀ x, |f x| ≤ B) ∧ ∀ i, (∫ z, f (z i) ∂μ) = 0) →
    let Y := fun z : Fin n → E => classSum F z
    let e := ∫ z, Y z ∂μ
    let v := classVariance F μ
    ∀ t : ℝ, 0 ≤ t →
    μ.real {z | t < |Y z - e|} ≤
      if t = 0 then 3 else if B=0 ∨ v+B*e=0 then 0 else
      3 * Real.exp (-t / (K*B) * Real.log (1 + B*t / (v + B*e)))

noncomputable def qMatrix (U V : RMat n r) (p : ℝ) (S : Rows n n) (X : RMat n n) : RMat n n :=
  Matrix.of fun i j => p⁻¹ * (∑ a, ∑ b,
    if a=i ∧ b=j then 0 else xi p S a b * X a b *
      pairing (tangentProj U V (unitEntry a b)) (unitEntry i j))
noncomputable def qBound (n : ℕ) (D t : ℝ) : ℝ :=
  2 * (n:ℝ)^2 * Real.exp (-t^2 / (2 + 2/3*D*t))

def claim_21 : Prop :=
  ∀ (n r m : ℕ) (U V : RMat n r) (X : RMat n n) (u : ℝ), sampleOK U V m u →
    let p := gridRate n n m
    let D := Real.sqrt (u*r/(n*p))
    let tail := fun t : ℝ => gridPr p (fun S => t*D*maxAbs X < maxAbs (qMatrix U V p S X))
    (∀ t : ℝ, 0 < t → tail t ≤ qBound n D t) ∧
    (∀ β : ℝ, 0 < β →
      let t := Real.sqrt (3*β*Real.log n)
      4*β/3 * u * r * Real.log n ≤ n*p →
        tail t ≤ qBound n D t ∧ qBound n D t ≤ 2 * (n:ℝ)^(2-β)) ∧
    (∀ β : ℝ, 2 < β →
      let t := Real.sqrt (6*β*Real.log n)
      8*β/3 * u * r * Real.log n ≤ n*p →
        tail t < 2 * (n:ℝ)^(-β) ∧ (0 < t → qBound n D t < 2 * (n:ℝ)^(-β)))

def crossMatrix (U V : RMat n r) (p : ℝ) (S : Rows n n) (X : RMat n n) : RMat n n :=
  Matrix.of fun i j => ∑ a, ∑ b, if i=a ∧ j=b then 0 else
    xi p S i j * xi p S a b * X i j * pairing (tangentProj U V (unitEntry a b)) (unitEntry i j)

def claim_22 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ β : ℝ, 2 < β → ∃ A : ℝ, 0 < A ∧
  ∀ (n r m : ℕ) (U V : RMat n r) (X : RMat n n) (u : ℝ), sampleOK U V m u →
    let p := gridRate n n m
    3 * u * r * β * Real.log n ≤ n*p →
    1 - A * (n:ℝ)^(-β) ≤ gridPr p (fun S =>
      (p⁻¹)^2 * ‖crossMatrix U V p S X‖ ≤ C * Real.sqrt (u*r) * β * Real.log n / p * maxAbs X)

def cubicBudget (n r m : ℕ) (u c β : ℝ) : Prop :=
  c * u^(4/3:ℝ) * n * (r:ℝ)^(5/3:ℝ) * (β * Real.log n) ≤ m

def claim_25 : Prop :=
  ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ β : ℝ, 2 < β → ∃ A : ℝ, 0 < A ∧
  ∀ (n r m : ℕ) (U V : RMat n r) (u : ℝ), sampleOK U V m u → cubicBudget n r m u c β →
    let p := gridRate n n m
    1 - A * (n:ℝ)^(-β) ≤ gridPr p (fun S => fNorm (hPower U V p S 3) ≤ C * u * r / n)

def claim_26 : Prop :=
  ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ β : ℝ, 2 < β → ∃ A : ℝ, 0 < A ∧
  ∀ (n r m : ℕ) (U V : RMat n r) (u : ℝ), sampleOK U V m u → cubicBudget n r m u c β →
    let p := gridRate n n m
    1 - A * (n:ℝ)^(-β) ≤ gridPr p (fun S =>
      rowSize (hPower U V p S 3 * V) ≤ C * Real.sqrt (u*r/n))

def claim_73 : Prop :=
  ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ β : ℝ, 2 < β → ∃ A : ℝ, 0 < A ∧
  ∀ (n r m : ℕ) (U V : RMat n r) (u : ℝ), sampleOK U V m u → cubicBudget n r m u c β →
    let p := gridRate n n m
    1 - A * (n:ℝ)^(-β) ≤ gridPr p (fun S =>
      let X := hPower U V p S 3
      rowSize (Xᵀ * U) ≤ C * Real.sqrt (u*r/n) ∧
      rowSize ((1 - proj U) * (X * V)) ≤ C * Real.sqrt (u*r/n))

noncomputable def vectored (V : RMat n r) (H : RMat n n) (p : ℝ) (S : Rows n n) : RMat n r :=
  Matrix.of fun i j => p⁻¹ * ∑ a, ∑ b, xi p S a b * H a b * (unitEntry a b * V) i j

def claim_27 : Prop :=
  ∀ (n r m : ℕ) (U V : RMat n r) (H : RMat n n) (u : ℝ), sampleOK U V m u →
  ∀ t : ℝ, 0 < t →
    let p := gridRate n n m
    let D := 2*n/(u*p) * (maxAbs H)^2 + 2/(3*p) * Real.sqrt r * maxAbs H
    gridPr p (fun S => Real.sqrt (u/n) ≤ maxAbs (vectored V H p S)) ≤
    if D=0 then 0 else 2 * (n:ℝ)^2 * Real.exp (-(1/D))

end Audit.A10219
