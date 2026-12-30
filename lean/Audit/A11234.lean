import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Logic.Equiv.Prod
import Mathlib.Data.Finset.Powerset
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A11234

open scoped Classical Matrix
open Finset

-- Real coordinates. We use the dual characterization of the nuclear norm.
variable {ι κ ν Ω : Type} [Fintype ι] [Fintype κ] [Fintype ν] [Fintype Ω]

noncomputable def rcLen (x : ι → ℝ) := Real.sqrt (x ⬝ᵥ x)
noncomputable def rcOne (x : ι → ℝ) := ∑ i, |x i|
noncomputable def rcTens (x : ι → ℝ) (y : κ → ℝ) : ι × κ → ℝ := fun a => x a.1 * y a.2
def RcSpec (X : ι × κ → ℝ) (c : ℝ) : Prop :=
  ∀ (x : ι → ℝ) (y : κ → ℝ), |rcTens x y ⬝ᵥ X| ≤ c * rcLen x * rcLen y
noncomputable def rcNuc (X : ι × κ → ℝ) : ℝ := sSup {v | ∃ Z, RcSpec Z 1 ∧ v = Z ⬝ᵥ X}
noncomputable def rcMask (B : ι → Bool) (x : ι → ℝ) : ι → ℝ := fun i => if B i then x i else 0
def rcNot (B : ι → Bool) : ι → Bool := fun i => !(B i)
noncomputable def rcQ (P : Matrix ι ι ℝ) (x : ι → ℝ) : ι → ℝ := x - P *ᵥ x
def RcSmall (x : ι → ℝ) (b : ℝ) := ∀ i, |x i| ≤ b
def RcProj (P : Matrix ι ι ℝ) (a : ℝ) : Prop :=
  Pᵀ = P ∧ P * P = P ∧ ∀ i, P i i ≤ a
def RcGeom (P : Matrix (ι × κ) (ι × κ) ℝ) (L J : ι × κ → ℝ) (a b : ℝ) : Prop :=
  RcProj P a ∧ P *ᵥ J = J ∧ P *ᵥ L = L ∧ RcSmall J b ∧ rcNuc L = J ⬝ᵥ L ∧
  (∀ Z c, 0 ≤ c → RcSpec Z c → RcSpec (rcQ P Z) c) ∧
  (∀ Z, RcSpec Z 1 → RcSpec (J + rcQ P Z) 1)
def RcExact (L S : ι × κ → ℝ) (l : ℝ) : Prop :=
  ∀ H, H ≠ 0 → rcNuc L + l * rcOne S < rcNuc (L + H) + l * rcOne (S - H)
def RcIso (U : Matrix ι ν ℝ) := ∀ i j, ∑ t, U t i * U t j = if i = j then (1 : ℝ) else 0
noncomputable def rcLow (U : Matrix ι ν ℝ) (V : Matrix κ ν ℝ) (s : ν → ℝ) : ι × κ → ℝ :=
  fun a => ∑ t, s t * U a.1 t * V a.2 t
noncomputable def rcSign (z : Bool) : ℝ := if z then 1 else -1
noncomputable def rcE (w : Ω → ℝ) (g : Ω → ℝ) := ∑ s, w s * g s
noncomputable def rcPr (w : Ω → ℝ) (A : Ω → Prop) := rcE w (fun s => if A s then 1 else 0)
def RcLaw (w : Ω → ℝ) := (∀ s, 0 ≤ w s) ∧ ∑ s, w s = 1
noncomputable def rcIID (w : Ω → ℝ) (v : ι → Ω) := ∏ i, w (v i)
noncomputable def rcCoin (p : ℝ) (z : Bool) : ℝ := if z then p else 1-p
noncomputable def rcBer (p : ℝ) (B : ι → Bool) : ℝ := rcIID (rcCoin p) B
noncomputable def rcBit (z : Bool) : ℝ := if z then 1 else 0

noncomputable def rcSum (A : κ → Matrix ι ι ℝ) (p : ℝ) (B : κ → Bool) :=
  ∑ i, (rcBit (B i) - p) • A i
noncomputable def rcAtom (P : Matrix ι ι ℝ) (i : ι) : Matrix ι ι ℝ :=
  Matrix.of (fun j k => P i j * P i k)
noncomputable def rcRem [DecidableEq ι] (U : Matrix ι ν ℝ) : Matrix ι ι ℝ :=
  1 - U * Uᵀ
noncomputable def rcTan [DecidableEq ι] [DecidableEq κ]
    (U : Matrix ι ν ℝ) (V : Matrix κ ν ℝ) : Matrix (ι × κ) (ι × κ) ℝ :=
  1 - Matrix.of fun i j => rcRem U i.1 j.1 * rcRem V i.2 j.2

noncomputable def rcOper (P : Matrix ι ι ℝ) (B : ι → Bool) (x : ι → ℝ) :=
  rcMask B (P *ᵥ rcMask B x)

noncomputable def rcStep (q : ℝ) (B : ι → Bool) (x : ι → ℝ) := q⁻¹ • rcMask B x - x

def RcAngle (P : Matrix ι ι ℝ) (B : ι → Bool) :=
  ∀ x, rcLen (rcMask B (P *ᵥ x)) ≤ rcLen x / 32

noncomputable def rcNoise (B z : ι → Bool) : ι → ℝ := rcMask B (fun i => rcSign (z i))

def RcDual (P : Matrix (ι × κ) (ι × κ) ℝ) (J : ι × κ → ℝ)
    (l : ℝ) (B z : ι × κ → Bool) :=
  ∃ W, rcQ P W = W ∧ RcSpec W (1/2) ∧
    rcLen (rcMask B (J + W) - l • rcNoise B z) ≤ l/4 ∧
    RcSmall (rcMask (rcNot B) (J + W)) (l/2)

def RcGolf (P : Matrix (ι × κ) (ι × κ) ℝ) (J : ι × κ → ℝ)
    (l : ℝ) (B : ι × κ → Bool) :=
  ∃ W, rcQ P W = W ∧ RcSpec W (1/4) ∧
    rcLen (rcMask B (J + W)) ≤ l/4 ∧ RcSmall (rcMask (rcNot B) (J + W)) (l/4)

def RcSparse (P : Matrix (ι × κ) (ι × κ) ℝ) (l : ℝ) (B z : ι × κ → Bool) :=
  ∃ W, rcQ P W = W ∧ RcSpec W (1/4) ∧
    rcMask B W = l • rcNoise B z ∧ RcSmall (rcMask (rcNot B) W) (l/4)

noncomputable def rcFlags (A : Finset ι) : ι → Bool := fun i => decide (i ∈ A)
noncomputable def rcKeep (S : ι → ℝ) (A : Finset ι) := rcMask (rcFlags A) S
noncomputable def rcSelect (S : ι → ℝ) (B z : ι → Bool) : Finset ι :=
  univ.filter fun i => B i = true ∧ z i = decide (0 ≤ S i)
noncomputable def rcPr2 (w : Ω → ℝ) (v : ν → ℝ) (f : Ω → ν → Prop) :=
  rcE w fun b => rcPr v (f b)

noncomputable def rcUniform (m : ℕ) (F : Finset ι → Prop) : ℝ :=
  (((powersetCard m (univ : Finset ι)).filter F).card : ℝ) / (powersetCard m (univ : Finset ι)).card

-- Error budgets at one pair of dimensions. The size variable s is the
-- square root of the longer side. Type arguments are explicit.
noncomputable def rcErrV (ι : Type) [Fintype ι] (t : ℝ) :=
  (Fintype.card ι : ℝ) * (2 * Real.exp (-(20*t)))
noncomputable def rcErrM (ι κ : Type) [Fintype ι] [Fintype κ] (s : ℝ) :=
  (5 : ℝ) ^ Fintype.card ι * 5 ^ Fintype.card κ * (2 * Real.exp (-(8*s^2)))

def RcRun (P : Matrix (ι × κ) (ι × κ) ℝ) (X : ι × κ → ℝ)
    (q b s : ℝ) (j : ℕ) (B : ι × κ → Bool) :=
  ∃ Y, rcMask B Y = 0 ∧ RcSpec (rcQ P Y) (64*s*b/q) ∧
    RcSmall Y (2*b/q) ∧ RcSmall (X - P *ᵥ Y) (b/4^j)

def rcMeet (A B : ι → Bool) : ι → Bool := fun i => !(A i) && B i

def RcSolve (P : Matrix ι ι ℝ) (B : ι → Bool) (T : (ι → ℝ) → ι → ℝ) :=
  ∀ x, T x - rcOper P B (T x) = x

-- Absolute choices shared by every dimension, matrix and fixed sign template.
noncomputable def rcP : ℝ := Real.exp (-262144)
noncomputable def rcRank : ℝ := 1/1099511627776
noncomputable def rcAlpha (t : ℝ) := 1/(549755813888*t^2)
noncomputable def rcU (s t : ℝ) := 1/(1048576*s*t)
noncomputable def rcJ (t : ℝ) : ℕ := 2 * ⌈t⌉₊
noncomputable def rcRate (t : ℝ) : ℝ := 1 - Real.exp (-262144 / (rcJ t : ℝ))
noncomputable def rcLong (ι κ : Type) [Fintype ι] [Fintype κ] : ℝ :=
  max (Fintype.card ι : ℝ) (Fintype.card κ : ℝ)
noncomputable def rcShort (ι κ : Type) [Fintype ι] [Fintype κ] : ℝ :=
  min (Fintype.card ι : ℝ) (Fintype.card κ : ℝ)

theorem rcl_dot_nn (x : ι → ℝ) : 0 ≤ x ⬝ᵥ x :=
  Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)

theorem rc_len_nn (x : ι → ℝ) : 0 ≤ rcLen x :=
  Real.sqrt_nonneg _

theorem rc_len_sq (x : ι → ℝ) : rcLen x ^ 2 = x ⬝ᵥ x :=
  Real.sq_sqrt (rcl_dot_nn x)

theorem rc_len_eq_zero (x : ι → ℝ) : rcLen x = 0 ↔ x = 0 :=
  (Real.sqrt_eq_zero (rcl_dot_nn x)).trans dotProduct_self_eq_zero

theorem rc_len_smul (c : ℝ) (x : ι → ℝ) : rcLen (c • x) = |c| * rcLen x := by
  unfold rcLen
  rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc,
    Real.sqrt_mul (mul_self_nonneg c), Real.sqrt_mul_self_eq_abs]

theorem rc_cs (x y : ι → ℝ) : |x ⬝ᵥ y| ≤ rcLen x * rcLen y := by
  unfold rcLen
  rw [← Real.sqrt_mul (rcl_dot_nn x)]
  apply Real.abs_le_sqrt
  simpa only [sq, dotProduct] using Finset.sum_mul_sq_le_sq_mul_sq univ x y

theorem rc_tri (x y : ι → ℝ) : rcLen (x + y) ≤ rcLen x + rcLen y := by
  apply (Real.sqrt_le_left (add_nonneg (rc_len_nn x) (rc_len_nn y))).mpr
  rw [add_dotProduct, dotProduct_add, dotProduct_add, dotProduct_comm y x]
  linarith only [rc_len_sq x, rc_len_sq y, (le_abs_self _).trans (rc_cs x y)]

theorem rc_len_le_one (x : ι → ℝ) : rcLen x ≤ rcOne x := by
  have hn : 0 ≤ rcOne x := Finset.sum_nonneg fun i _ => abs_nonneg (x i)
  apply (Real.sqrt_le_left hn).mpr
  simpa only [sq, abs_mul_abs_self, dotProduct, rcOne] using
    Finset.sum_sq_le_sq_sum_of_nonneg (s := univ) (f := fun i => |x i|)
      (fun i _ => abs_nonneg (x i))

theorem rc_len_tens (x : ι → ℝ) (y : κ → ℝ) :
    rcLen (rcTens x y) = rcLen x * rcLen y := by
  unfold rcLen
  rw [← Real.sqrt_mul (rcl_dot_nn x)]
  congr 1
  unfold dotProduct rcTens
  rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    mul_mul_mul_comm (x i) (y j) (x i) (y j)

theorem rc_spec_len (X : ι × κ → ℝ) : RcSpec X (rcLen X) := by
  intro x y
  rw [mul_assoc, ← rc_len_tens, mul_comm]
  exact rc_cs (rcTens x y) X

omit [Fintype ι] in
theorem rc_mask_add (B : ι → Bool) (x y : ι → ℝ) :
    rcMask B (x + y) = rcMask B x + rcMask B y := by
  funext i
  cases h : B i <;> simp [rcMask, h]

omit [Fintype ι] in
theorem rc_mask_sub (B : ι → Bool) (x y : ι → ℝ) :
    rcMask B (x - y) = rcMask B x - rcMask B y := by
  funext i
  cases h : B i <;> simp [rcMask, h]

omit [Fintype ι] in
theorem rc_mask_smul (B : ι → Bool) (c : ℝ) (x : ι → ℝ) :
    rcMask B (c • x) = c • rcMask B x := by
  funext i
  cases h : B i <;> simp [rcMask, h]

omit [Fintype ι] in
theorem rc_mask_id (B : ι → Bool) (x : ι → ℝ) :
    rcMask B (rcMask B x) = rcMask B x := by
  funext i
  cases h : B i <;> simp [rcMask, h]

omit [Fintype ι] in
theorem rc_mask_zero (B : ι → Bool) : rcMask B 0 = 0 := by
  funext i
  simp [rcMask]

omit [Fintype ι] in
theorem rc_mask_not (B : ι → Bool) (x : ι → ℝ) :
    rcMask (rcNot B) (rcMask B x) = 0 := by
  funext i
  cases h : B i <;> simp [rcMask, rcNot, h]

omit [Fintype ι] in
theorem rc_mask_split (B : ι → Bool) (x : ι → ℝ) :
    rcMask B x + rcMask (rcNot B) x = x := by
  funext i
  cases h : B i <;> simp [rcMask, rcNot, h]

theorem rc_mask_dot (B : ι → Bool) (x y : ι → ℝ) :
    rcMask B x ⬝ᵥ y = x ⬝ᵥ rcMask B y := by
  unfold dotProduct
  apply Finset.sum_congr rfl
  intro i _
  cases h : B i <;> simp [rcMask, h]

theorem rc_mask_len (B : ι → Bool) (x : ι → ℝ) :
    rcLen (rcMask B x) ≤ rcLen x := by
  unfold rcLen dotProduct
  apply Real.sqrt_le_sqrt
  apply Finset.sum_le_sum
  intro i _
  by_cases h : B i = true
  · simp [rcMask, h]
  · simpa [rcMask, h] using mul_self_nonneg (x i)

omit [Fintype ι] in
theorem rc_mask_bound (B : ι → Bool) {x : ι → ℝ} {b : ℝ}
    (hb : 0 ≤ b) (hx : RcSmall x b) : RcSmall (rcMask B x) b := by
  intro i
  unfold rcMask
  split
  · exact hx i
  · rwa [abs_zero]

theorem rc_small_dot {x : ι → ℝ} {b : ℝ} (hx : RcSmall x b) (y : ι → ℝ) :
    |x ⬝ᵥ y| ≤ b * rcOne y := by
  unfold dotProduct rcOne
  rw [Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro i _
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (hx i) (abs_nonneg _)

theorem rc_p_dot {P : Matrix ι ι ℝ} {a : ℝ} (h : RcProj P a) (x y : ι → ℝ) :
    (P *ᵥ x) ⬝ᵥ y = x ⬝ᵥ (P *ᵥ y) := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, h.1]

theorem rc_p_id {P : Matrix ι ι ℝ} {a : ℝ} (h : RcProj P a) (x : ι → ℝ) :
    P *ᵥ (P *ᵥ x) = P *ᵥ x := by
  rw [Matrix.mulVec_mulVec, h.2.1]

theorem rc_q_id {P : Matrix ι ι ℝ} {a : ℝ} (h : RcProj P a) (x : ι → ℝ) :
    rcQ P (rcQ P x) = rcQ P x := by
  unfold rcQ
  rw [Matrix.mulVec_sub, rc_p_id h, sub_self, sub_zero]

theorem rc_q_dot {P : Matrix ι ι ℝ} {a : ℝ} (h : RcProj P a) (x y : ι → ℝ) :
    rcQ P x ⬝ᵥ y = x ⬝ᵥ rcQ P y := by
  unfold rcQ
  rw [sub_dotProduct, dotProduct_sub, rc_p_dot h]

theorem rcpr_len {x y : ι → ℝ} (h : y ⬝ᵥ y = x ⬝ᵥ y) : rcLen y ≤ rcLen x := by
  apply Real.sqrt_le_sqrt
  have hsub := rcl_dot_nn (x - y)
  rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, dotProduct_comm y x, ← h,
    sub_self, sub_zero] at hsub
  exact sub_nonneg.mp hsub

theorem rc_p_len {P : Matrix ι ι ℝ} {a : ℝ} (h : RcProj P a) (x : ι → ℝ) :
    rcLen (P *ᵥ x) ≤ rcLen x := by
  apply rcpr_len
  rw [rc_p_dot h, rc_p_id h]

theorem rc_q_len {P : Matrix ι ι ℝ} {a : ℝ} (h : RcProj P a) (x : ι → ℝ) :
    rcLen (rcQ P x) ≤ rcLen x := by
  apply rcpr_len
  rw [rc_q_dot h, rc_q_id h]

theorem rcpr_rows {P : Matrix ι ι ℝ} {a : ℝ} (h : RcProj P a) (i j : ι) :
    P i ⬝ᵥ P j = P i j := by
  change (P * Pᵀ) i j = P i j
  rw [h.1, h.2.1]

theorem rc_p_row {P : Matrix ι ι ℝ} {a : ℝ} (h : RcProj P a) (i : ι) :
    rcLen (P i) ^ 2 ≤ a := by
  rw [rc_len_sq, rcpr_rows h]
  exact h.2.2 i

theorem rc_p_ent {P : Matrix ι ι ℝ} {a : ℝ} (h : RcProj P a) (i j : ι) :
    |P i j| ≤ a := by
  rw [← rcpr_rows h]
  apply (rc_cs (P i) (P j)).trans
  linarith only [rc_p_row h i, rc_p_row h j, sq_nonneg (rcLen (P i) - rcLen (P j))]

theorem rc_q_add (P : Matrix ι ι ℝ) (x y : ι → ℝ) :
    rcQ P (x + y) = rcQ P x + rcQ P y := by
  unfold rcQ
  rw [Matrix.mulVec_add, add_sub_add_comm]

theorem rc_q_smul (P : Matrix ι ι ℝ) (c : ℝ) (x : ι → ℝ) :
    rcQ P (c • x) = c • rcQ P x := by
  unfold rcQ
  rw [Matrix.mulVec_smul, smul_sub]

theorem rc_spec_zero : RcSpec (0 : ι × κ → ℝ) 0 := by
  intro x y
  simp

theorem rc_spec_mono {X : ι × κ → ℝ} {b c : ℝ} (h : RcSpec X b) (he : b ≤ c) :
    RcSpec X c := by
  intro x y
  exact (h x y).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right he (rc_len_nn x)) (rc_len_nn y))

theorem rc_spec_add {X Y : ι × κ → ℝ} {b c : ℝ} (h : RcSpec X b) (g : RcSpec Y c) :
    RcSpec (X + Y) (b + c) := by
  intro x y
  rw [dotProduct_add, add_mul, add_mul]
  exact (abs_add_le ..).trans (add_le_add (h x y) (g x y))

theorem rc_spec_smul {X : ι × κ → ℝ} {b : ℝ} (h : RcSpec X b) (r : ℝ) :
    RcSpec (r • X) (|r| * b) := by
  intro x y
  rw [dotProduct_smul, smul_eq_mul, abs_mul, mul_assoc |r| b, mul_assoc |r|]
  exact mul_le_mul_of_nonneg_left (h x y) (abs_nonneg r)

theorem rc_spec_neg {X : ι × κ → ℝ} {b : ℝ} (h : RcSpec X b) : RcSpec (-X) b := by
  intro x y
  rw [dotProduct_neg, abs_neg]
  exact h x y

theorem rc_normalize (X : ι → ℝ) (h : X ≠ 0) : rcLen ((rcLen X)⁻¹ • X) = 1 := by
  rw [rc_len_smul, abs_of_nonneg (inv_nonneg.mpr (rc_len_nn X))]
  exact inv_mul_cancel₀ ((rc_len_eq_zero X).not.mpr h)

omit [Fintype ι] in
theorem rc_small_add {X Y : ι → ℝ} {b c : ℝ} (h : RcSmall X b) (g : RcSmall Y c) :
    RcSmall (X + Y) (b + c) := by
  intro i
  rw [Pi.add_apply]
  exact (abs_add_le ..).trans (add_le_add (h i) (g i))

omit [Fintype ι] in
theorem rc_small_smul {X : ι → ℝ} {b : ℝ} (h : RcSmall X b) (r : ℝ) :
    RcSmall (r • X) (|r| * b) := by
  intro i
  rw [Pi.smul_apply, smul_eq_mul, abs_mul]
  exact mul_le_mul_of_nonneg_left (h i) (abs_nonneg r)

theorem rc_nuc_le {X : ι × κ → ℝ} {c : ℝ}
    (h : ∀ Z, RcSpec Z 1 → Z ⬝ᵥ X ≤ c) : rcNuc X ≤ c := by
  have h0 : RcSpec (0 : ι × κ → ℝ) 1 := by
    intro x y
    rw [dotProduct_zero, abs_zero, one_mul]
    exact mul_nonneg (rc_len_nn x) (rc_len_nn y)
  refine csSup_le ⟨_, 0, h0, rfl⟩ ?_
  rintro _ ⟨Z, hZ, rfl⟩
  exact h Z hZ

theorem rcnu_entry {Z : ι × κ → ℝ} (h : RcSpec Z 1) (a : ι × κ) : |Z a| ≤ 1 := by
  obtain ⟨i, j⟩ := a
  have ht : rcTens (Pi.single i 1) (Pi.single j 1) = Pi.single (i, j) 1 := by
    funext ⟨p, q⟩
    by_cases hp : p = i <;> by_cases hq : q = j <;> simp [rcTens, hp, hq]
  have hh := h (Pi.single i 1) (Pi.single j 1)
  rw [ht] at hh
  simpa [rcLen] using hh

theorem rc_le_nuc {Z : ι × κ → ℝ} (h : RcSpec Z 1) (X : ι × κ → ℝ) :
    Z ⬝ᵥ X ≤ rcNuc X := by
  refine le_csSup ⟨rcOne X, ?_⟩ ⟨Z, h, rfl⟩
  rintro _ ⟨Y, hY, rfl⟩
  apply Finset.sum_le_sum
  intro a _
  calc
    Y a * X a ≤ |Y a * X a| := le_abs_self _
    _ ≤ |X a| := by
      rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (rcnu_entry hY a)

theorem rcnu_pair (Z : ι × κ → ℝ) (U : Matrix ι ν ℝ) (V : Matrix κ ν ℝ) (s : ν → ℝ) :
    Z ⬝ᵥ rcLow U V s =
      ∑ i, s i * (rcTens (fun p => U p i) (fun q => V q i) ⬝ᵥ Z) := by
  rw [dotProduct_comm]
  simp only [dotProduct, rcLow, rcTens, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [mul_assoc]

theorem rcnu_tens (x x' : ι → ℝ) (y y' : κ → ℝ) :
    rcTens x y ⬝ᵥ rcTens x' y' = (x ⬝ᵥ x') * (y ⬝ᵥ y') := by
  unfold dotProduct rcTens
  rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    mul_mul_mul_comm (x i) (y j) (x' i) (y' j)

theorem rc_jpair {U : Matrix ι ν ℝ} {V : Matrix κ ν ℝ}
    (hu : RcIso U) (hv : RcIso V) (s : ν → ℝ) :
    rcLow U V (fun _ => 1) ⬝ᵥ rcLow U V s = ∑ i, s i := by
  rw [rcnu_pair]
  apply Finset.sum_congr rfl
  intro i _
  rw [rcnu_pair]
  simp only [rcnu_tens]
  unfold RcIso at hu hv
  simp [dotProduct, hu, hv]

theorem rc_nuc_svd {U : Matrix ι ν ℝ} {V : Matrix κ ν ℝ} {s : ν → ℝ}
    (hu : RcIso U) (hv : RcIso V) (hs : ∀ i, 0 < s i)
    (hj : RcSpec (rcLow U V (fun _ => 1)) 1) :
    rcNuc (rcLow U V s) = rcLow U V (fun _ => 1) ⬝ᵥ rcLow U V s := by
  refine le_antisymm (rc_nuc_le ?_) (rc_le_nuc hj _)
  intro Z hZ
  rw [rc_jpair hu hv, rcnu_pair]
  apply Finset.sum_le_sum
  intro i _
  apply mul_le_of_le_one_right (hs i).le
  apply (le_abs_self _).trans
  simpa [rcLen, dotProduct, hu i i, hv i i] using hZ (fun p => U p i) (fun q => V q i)

omit [Fintype ν] in
theorem rc_isoT [DecidableEq ν] {U : Matrix ι ν ℝ} (hu : RcIso U) :
    Uᵀ * U = 1 := by
  apply Matrix.ext
  intro i j
  by_cases h : i = j <;>
    simpa [Matrix.mul_apply, Matrix.one_apply, h] using hu i j

theorem rc_rem_mul [DecidableEq ι] {U : Matrix ι ν ℝ} (hu : RcIso U) :
    rcRem U * U = 0 := by
  unfold rcRem
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, rc_isoT hu, Matrix.mul_one, sub_self]

omit [Fintype ι] in
theorem rcta_diag [DecidableEq ι] (U : Matrix ι ν ℝ) (i : ι) :
    rcRem U i i = 1 - U i ⬝ᵥ U i := by
  rw [rcRem, Matrix.sub_apply, Matrix.one_apply_eq]
  rfl

theorem rc_rem_proj [DecidableEq ι] {U : Matrix ι ν ℝ} (hu : RcIso U) :
    RcProj (rcRem U) 1 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [rcRem, Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_mul,
      Matrix.transpose_transpose]
  · change rcRem U * (1 - U * Uᵀ) = rcRem U
    rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, rc_rem_mul hu,
      Matrix.zero_mul, sub_zero]
  · intro i
    rw [rcta_diag]
    exact sub_le_self _ (rcl_dot_nn _)

theorem rcta_kron_sq {P : Matrix ι ι ℝ} {Q : Matrix κ κ ℝ}
    (hp : P * P = P) (hq : Q * Q = Q) :
    let R := Matrix.of fun (i j : ι × κ) => P i.1 j.1 * Q i.2 j.2
    R * R = R := by
  intro R
  apply Matrix.ext
  intro i j
  calc
    (R * R) i j = (P * P) i.1 j.1 * (Q * Q) i.2 j.2 := by
      rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.mul_apply, Matrix.mul_apply,
        Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
        mul_mul_mul_comm (P i.1 a) (Q i.2 b) (P a j.1) (Q b j.2)
    _ = R i j := by
      change _ = P i.1 j.1 * Q i.2 j.2
      rw [hp, hq]

theorem rc_tan_proj [DecidableEq ι] [DecidableEq κ] {U : Matrix ι ν ℝ}
    {V : Matrix κ ν ℝ} (hu : RcIso U) (hv : RcIso V) {r s : ℝ}
    (h1 : ∀ i, U i ⬝ᵥ U i ≤ r) (h2 : ∀ i, V i ⬝ᵥ V i ≤ s) :
    RcProj (rcTan U V) (r + s) := by
  have hp := rc_rem_proj hu
  have hq := rc_rem_proj hv
  let R := Matrix.of fun (i j : ι × κ) => rcRem U i.1 j.1 * rcRem V i.2 j.2
  have hr : Rᵀ = R := by
    apply Matrix.ext
    intro i j
    change (rcRem U)ᵀ i.1 j.1 * (rcRem V)ᵀ i.2 j.2 = rcRem U i.1 j.1 * rcRem V i.2 j.2
    rw [hp.1, hq.1]
  have hr2 : R * R = R := rcta_kron_sq hp.2.1 hq.2.1
  change RcProj (1 - R) (r + s)
  refine ⟨?_, ?_, ?_⟩
  · rw [Matrix.transpose_sub, Matrix.transpose_one, hr]
  · rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, Matrix.one_mul, hr2,
      sub_self, sub_zero]
  · intro i
    rw [Matrix.sub_apply, Matrix.one_apply_eq]
    change 1 - rcRem U i.1 i.1 * rcRem V i.2 i.2 ≤ r + s
    rw [rcta_diag, rcta_diag]
    linarith only [h1 i.1, h2 i.2, mul_nonneg (rcl_dot_nn (U i.1)) (rcl_dot_nn (V i.2))]

theorem rc_q_tens [DecidableEq ι] [DecidableEq κ]
    (U : Matrix ι ν ℝ) (V : Matrix κ ν ℝ) (x : ι → ℝ) (y : κ → ℝ) :
    rcQ (rcTan U V) (rcTens x y) = rcTens (rcRem U *ᵥ x) (rcRem V *ᵥ y) := by
  rw [rcQ, rcTan, Matrix.sub_mulVec, Matrix.one_mulVec, sub_sub_cancel]
  funext a
  change rcTens (rcRem U a.1) (rcRem V a.2) ⬝ᵥ rcTens x y =
    (rcRem U a.1 ⬝ᵥ x) * (rcRem V a.2 ⬝ᵥ y)
  unfold dotProduct rcTens
  rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    mul_mul_mul_comm (rcRem U a.1 i) (rcRem V a.2 j) (x i) (y j)

theorem rc_low_dot (U : Matrix ι ν ℝ) (V : Matrix κ ν ℝ) (s : ν → ℝ)
    (x : ι → ℝ) (y : κ → ℝ) :
    rcTens x y ⬝ᵥ rcLow U V s = ∑ t, s t * (Uᵀ *ᵥ x) t * (Vᵀ *ᵥ y) t := by
  simp only [dotProduct, rcTens, rcLow, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Fintype.sum_prod_type, mul_assoc]
  simp only [Matrix.mulVec, Matrix.transpose_apply, dotProduct]
  rw [Finset.sum_mul_sum]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

theorem rc_tan_low [DecidableEq ι] [DecidableEq κ] {U : Matrix ι ν ℝ}
    (V : Matrix κ ν ℝ) (hu : RcIso U) (s : ν → ℝ) :
    rcTan U V *ᵥ rcLow U V s = rcLow U V s := by
  rw [rcTan, Matrix.sub_mulVec, Matrix.one_mulVec]
  funext a
  change rcLow U V s a - rcTens (rcRem U a.1) (rcRem V a.2) ⬝ᵥ rcLow U V s = _
  have hz (t : ν) : (Uᵀ *ᵥ rcRem U a.1) t = 0 := by
    rw [Matrix.mulVec_transpose]
    change (rcRem U * U) a.1 t = 0
    rw [rc_rem_mul hu]
    rfl
  simp only [rc_low_dot, hz, mul_zero, zero_mul, Finset.sum_const_zero, sub_zero]

theorem rc_pyth [DecidableEq ι] {U : Matrix ι ν ℝ} (hu : RcIso U) (x : ι → ℝ) :
    rcLen (Uᵀ *ᵥ x) ^ 2 + rcLen (rcRem U *ᵥ x) ^ 2 = rcLen x ^ 2 := by
  rw [rc_len_sq, rc_len_sq, rc_len_sq, rc_p_dot (rc_rem_proj hu), rc_p_id (rc_rem_proj hu),
    rcRem, Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec,
    dotProduct_sub, Matrix.dotProduct_mulVec x U, ← Matrix.mulVec_transpose]
  ring

theorem rcgm_cs2 {a b c d u v : ℝ} (hx : a ^ 2 + b ^ 2 = u ^ 2)
    (hy : c ^ 2 + d ^ 2 = v ^ 2) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    a * c + b * d ≤ u * v := by
  apply le_of_sq_le_sq _ (mul_nonneg hu hv)
  rw [mul_pow, ← hx, ← hy]
  linarith only [sq_nonneg (a * d - b * c)]

theorem rcgm_qspec [DecidableEq ι] [DecidableEq κ] {U : Matrix ι ν ℝ}
    {V : Matrix κ ν ℝ} {a : ℝ} (hu : RcIso U) (hv : RcIso V)
    (hp : RcProj (rcTan U V) a) (Z : ι × κ → ℝ) (c : ℝ) (hc : 0 ≤ c)
    (hz : RcSpec Z c) : RcSpec (rcQ (rcTan U V) Z) c := by
  intro x y
  rw [← rc_q_dot hp, rc_q_tens]
  apply (hz _ _).trans
  exact mul_le_mul (mul_le_mul_of_nonneg_left (rc_p_len (rc_rem_proj hu) x) hc)
    (rc_p_len (rc_rem_proj hv) y) (rc_len_nn _) (mul_nonneg hc (rc_len_nn x))

theorem rcgm_sum [DecidableEq ι] [DecidableEq κ] {U : Matrix ι ν ℝ}
    {V : Matrix κ ν ℝ} {a : ℝ} (hu : RcIso U) (hv : RcIso V)
    (hp : RcProj (rcTan U V) a) (Z : ι × κ → ℝ) (hz : RcSpec Z 1) :
    RcSpec (rcLow U V (fun _ => 1) + rcQ (rcTan U V) Z) 1 := by
  intro x y
  rw [dotProduct_add, ← rc_q_dot hp, rc_q_tens, rc_low_dot, one_mul]
  simp only [one_mul]
  refine (abs_add_le ..).trans ((add_le_add (rc_cs (Uᵀ *ᵥ x) (Vᵀ *ᵥ y))
    (hz (rcRem U *ᵥ x) (rcRem V *ᵥ y))).trans ?_)
  rw [one_mul]
  exact rcgm_cs2 (rc_pyth hu x) (rc_pyth hv y) (rc_len_nn x) (rc_len_nn y)

theorem rc_geom [DecidableEq ι] [DecidableEq κ] {U : Matrix ι ν ℝ}
    {V : Matrix κ ν ℝ} {s : ν → ℝ} {a b r t : ℝ}
    (hu : RcIso U) (hv : RcIso V) (hs : ∀ i, 0 < s i)
    (h1 : ∀ i, U i ⬝ᵥ U i ≤ r) (h2 : ∀ i, V i ⬝ᵥ V i ≤ t)
    (h3 : r + t ≤ a) (h4 : RcSmall (rcLow U V (fun _ => 1)) b) :
    RcGeom (rcTan U V) (rcLow U V s) (rcLow U V (fun _ => 1)) a b := by
  have hp := rc_tan_proj hu hv h1 h2
  have hj := rcgm_sum hu hv hp 0 (rc_spec_mono rc_spec_zero zero_le_one)
  rw [rcQ, Matrix.mulVec_zero, sub_zero, add_zero] at hj
  exact ⟨⟨hp.1, hp.2.1, fun i => (hp.2.2 i).trans h3⟩, rc_tan_low V hu _,
    rc_tan_low V hu s, h4, rc_nuc_svd hu hv hs hj, rcgm_qspec hu hv hp, rcgm_sum hu hv hp⟩

-- Theorem 1.1. The rectangular statement includes the square case.
-- [REPAIR] Lines 669-684, 712-736, 759-792 in the TeX source specify the
-- objective, the compact SVD and the fixed-template support model. All
-- dimensions are positive, while the rank and support size can be zero.
-- [REPAIR] Both dimensions must be positive for the normalized expressions.
-- We require 0 < μ explicitly for the inverse in lines 771 and 778. At N > 1
-- zero makes the inverse undefined and negative μ would make the rank bound
-- negative, even if the rank were zero. Thus no admissible case is removed.
-- At N = 1 the printed log denominator vanishes and our extension is trivial.
-- The dual unit ball defines the nuclear norm. rc_nuc_svd and rc_jpair
-- identify it with the sum of singular values on every supplied compact SVD.
-- All feasible pairs differ from the true pair by (H,-H). rcExact demands
-- strict improvement over each distinct feasible pair. Thus exact recovery
-- does not depend on the choice among minimizers.
-- The probability is over a uniform m-subset, with S fixed before sampling.
-- We also exhibit ρs ≤ 1, so m never exceeds the number of positions.
-- Zeros in the template are allowed as in lines 785-792. The condition on
-- rank is multiplied through by mu log^2 N, so at N=1 the conclusion uses
-- the trivial bound with c >= 1. Constants precede every matrix parameter.
def claim_1 : Prop :=
  ∃ c ρr ρs : ℝ, 0 < c ∧ 0 < ρr ∧ 0 < ρs ∧ ρs ≤ 1 ∧
  ∀ (n₁ n₂ r m : ℕ), 0 < n₁ → 0 < n₂ →
  ∀ (U : Matrix (Fin n₁) (Fin r) ℝ) (V : Matrix (Fin n₂) (Fin r) ℝ)
    (σ : Fin r → ℝ) (μ : ℝ) (S : Fin n₁ × Fin n₂ → ℝ),
    RcIso U → RcIso V → (∀ i, 0 < σ i) → 0 < μ →
    (∀ i, U i ⬝ᵥ U i ≤ μ * r / n₁) →
    (∀ i, V i ⬝ᵥ V i ≤ μ * r / n₂) →
    RcSmall (rcLow U V (fun _ => 1)) (Real.sqrt (μ * r / ((n₁:ℝ) * n₂))) →
    μ * r * Real.log (rcLong (Fin n₁) (Fin n₂)) ^ 2 ≤ ρr * rcShort (Fin n₁) (Fin n₂) →
    (m:ℝ) ≤ ρs * ((n₁:ℝ) * n₂) →
    rcUniform m (fun A => ¬ RcExact (rcLow U V σ) (rcKeep S A)
      (Real.sqrt (rcLong (Fin n₁) (Fin n₂)))⁻¹) ≤ c / rcLong (Fin n₁) (Fin n₂) ^ 10


theorem rcp_pr (w : Ω → ℝ) (A : Ω → Prop) :
    rcPr w A = ∑ s, if A s then w s else 0 := by
  simp only [rcPr, rcE, mul_ite, mul_one, mul_zero]

theorem rc_prob_nn {w : Ω → ℝ} (hw : RcLaw w) (A : Ω → Prop) : 0 ≤ rcPr w A := by
  rw [rcp_pr]
  exact sum_nonneg fun s _ => ite_nonneg (hw.1 s) le_rfl

theorem rc_prob_le_one {w : Ω → ℝ} (hw : RcLaw w) (A : Ω → Prop) : rcPr w A ≤ 1 := by
  rw [rcp_pr, ← hw.2]
  apply sum_le_sum
  intro s _
  split
  · exact le_rfl
  · exact hw.1 s

theorem rc_prob_mono {w : Ω → ℝ} (hw : RcLaw w) {A B : Ω → Prop}
    (h : ∀ s, A s → B s) : rcPr w A ≤ rcPr w B := by
  rw [rcp_pr, rcp_pr]
  apply sum_le_sum
  intro s _
  by_cases ha : A s
  · simp [ha, h s ha]
  · rw [ite_eq_right ha]
    exact ite_nonneg (hw.1 s) le_rfl

theorem rc_prob_or {w : Ω → ℝ} (hw : RcLaw w) (A B : Ω → Prop) :
    rcPr w (fun s => A s ∨ B s) ≤ rcPr w A + rcPr w B := by
  rw [rcp_pr, rcp_pr, rcp_pr, ← sum_add_distrib]
  apply sum_le_sum
  intro s _
  by_cases ha : A s
  · rw [ite_eq_left (Or.inl ha), ite_eq_left ha]
    exact le_add_of_nonneg_right (ite_nonneg (hw.1 s) le_rfl)
  · simp [ha]

theorem rc_prob_exists {w : Ω → ℝ} (hw : RcLaw w) (F : ι → Ω → Prop) :
    rcPr w (fun s => ∃ i, F i s) ≤ ∑ i, rcPr w (F i) := by
  simp_rw [rcp_pr]
  rw [sum_comm]
  apply sum_le_sum
  intro s _
  have hnn : ∀ i ∈ (univ : Finset ι), 0 ≤ if F i s then w s else 0 :=
    fun _ _ => ite_nonneg (hw.1 s) le_rfl
  by_cases he : ∃ i, F i s
  · rw [ite_eq_left he]
    obtain ⟨i, hi⟩ := he
    simpa only [ite_eq_left hi] using single_le_sum hnn (mem_univ i)
  · rw [ite_eq_right he]
    exact sum_nonneg hnn

theorem rc_prob_compl {w : Ω → ℝ} (hw : RcLaw w) (A : Ω → Prop) :
    rcPr w (fun s => ¬ A s) = 1 - rcPr w A := by
  rw [rcp_pr, rcp_pr, ← hw.2, ← sum_sub_distrib]
  apply sum_congr rfl
  intro s _
  by_cases ha : A s <;> simp [ha]

theorem rc_iid (ι : Type) [Fintype ι] {w : Ω → ℝ} (hw : RcLaw w) :
    RcLaw (rcIID w : (ι → Ω) → ℝ) := by
  refine ⟨fun s => prod_nonneg fun i _ => hw.1 (s i), ?_⟩
  simpa only [rcIID, hw.2, prod_const_one] using
    (Fintype.prod_sum (κ := fun _ : ι => Ω) (fun _ => w)).symm

theorem rc_coin {p : ℝ} (h : 0 ≤ p) (h1 : p ≤ 1) : RcLaw (rcCoin p) := by
  constructor
  · exact fun _ => ite_nonneg h (sub_nonneg.mpr h1)
  · rw [Fintype.sum_bool]
    simp [rcCoin]

theorem rc_ber (ι : Type) [Fintype ι] {p : ℝ} (h : 0 ≤ p) (h1 : p ≤ 1) :
    RcLaw (rcBer p : (ι → Bool) → ℝ) :=
  rc_iid ι (rc_coin h h1)

theorem rc_factor (w : Ω → ℝ) (f : ι → Ω → ℝ) :
    rcE (rcIID w) (fun s : ι → Ω => ∏ i, f i (s i)) = ∏ i, rcE w (f i) := by
  simp only [rcE, rcIID, ← prod_mul_distrib]
  exact (Fintype.prod_sum (κ := fun _ : ι => Ω) (fun i s => w s * f i s)).symm


theorem rcfac_transfer (w : Ω → ℝ) (v : ν → ℝ) (f : Ω → ν)
    (hm : ∀ y, rcPr w (fun z => f z = y) = v y) (g : ν → ℝ) :
    rcE w (fun z => g (f z)) = rcE v g := by
  unfold rcE
  simp_rw [← hm, rcp_pr, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro z _
  simp [ite_mul]

theorem rc_push (w : Ω → ℝ) (v : ν → ℝ) (h : ι → Ω → ν)
    (hm : ∀ i y, rcPr w (fun z => h i z = y) = v y) (g : (ι → ν) → ℝ) :
    rcE (rcIID w) (fun s : ι → Ω => g (fun i => h i (s i))) = rcE (rcIID v) g := by
  refine rcfac_transfer (rcIID w) (rcIID v) (fun s i => h i (s i)) ?_ g
  intro y
  calc
    _ = rcE (rcIID w) (fun s : ι → Ω => ∏ i, if h i (s i) = y i then 1 else 0) := by
      simp only [rcPr, Fintype.prod_boole, funext_iff]
    _ = ∏ i, rcPr w (fun z => h i z = y i) :=
      rc_factor w (fun i z => if h i z = y i then 1 else 0)
    _ = rcIID v y := by simp only [hm, rcIID]

theorem rc_joint (w : Ω → ℝ) (v : ν → ℝ) (g : (ι → Ω) → (ι → ν) → ℝ) :
    rcE (rcIID w) (fun s => rcE (rcIID v) (g s)) =
      rcE (rcIID (fun x : Ω × ν => w x.1 * v x.2))
        (fun s : ι → Ω × ν => g (fun i => (s i).1) (fun i => (s i).2)) := by
  simp only [rcE, mul_sum]
  rw [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv
    (Equiv.arrowProdEquivProdArrow ι (fun _ => Ω) (fun _ => ν)).symm _ _ ?_
  intro s
  change rcIID w s.1 * (rcIID v s.2 * g s.1 s.2) =
    (∏ i, w (s.1 i) * v (s.2 i)) * g s.1 s.2
  rw [prod_mul_distrib, mul_assoc]
  rfl

def rcsel_hit (a : Bool) (x : Bool × Bool) : Bool :=
  decide (x.1 = true ∧ x.2 = a)

theorem rcsel_coin (p : ℝ) (a y : Bool) :
    rcPr (fun x : Bool × Bool => rcCoin p x.1 * rcCoin (1/2) x.2)
      (fun x => rcsel_hit a x = y) = rcCoin (p/2) y := by
  cases a <;> cases y <;>
    simp [rcp_pr, Fintype.sum_prod_type, rcCoin, rcsel_hit] <;> ring

theorem rc_select (S : ι → ℝ) (p : ℝ) (F : Finset ι → Prop) :
    rcPr2 (rcBer p) (rcBer (1/2)) (fun B z => F (rcSelect S B z)) =
      rcPr (rcBer (p/2)) (fun B : ι → Bool => F (univ.filter (fun i => B i = true))) := by
  unfold rcPr2 rcPr rcBer
  rw [rc_joint (rcCoin p) (rcCoin (1/2))
    (fun B z => if F (rcSelect S B z) then 1 else 0)]
  simpa only [rcsel_hit, decide_eq_true_eq, rcSelect] using
    (rc_push (fun x : Bool × Bool => rcCoin p x.1 * rcCoin (1/2) x.2) (rcCoin (p/2))
      (fun i => rcsel_hit (decide (0 ≤ S i))) (fun i => rcsel_coin p (decide (0 ≤ S i)))
      (fun B => if F (univ.filter (fun i => B i = true)) then 1 else 0))

theorem rc_bad_mono (L S : ι × κ → ℝ) {l : ℝ} (hl : 0 ≤ l)
    (A B : Finset (ι × κ)) (hab : A ⊆ B) (h : ¬ RcExact L (rcKeep S A) l) :
    ¬ RcExact L (rcKeep S B) l := by
  intro hb
  apply h
  intro H hn
  have hd : rcOne (rcKeep S B - H) - rcOne (rcKeep S B) ≤
      rcOne (rcKeep S A - H) - rcOne (rcKeep S A) := by
    unfold rcOne
    rw [← sum_sub_distrib, ← sum_sub_distrib]
    apply sum_le_sum
    intro i _
    simp only [Pi.sub_apply, rcKeep, rcMask, rcFlags, decide_eq_true_eq]
    by_cases ha : i ∈ A
    · simp [ha, hab ha]
    by_cases hi : i ∈ B
    · simp only [ite_eq_left hi, ite_eq_right ha, zero_sub, abs_neg, abs_zero, sub_zero]
      apply sub_le_iff_le_add.mpr
      simpa only [sub_zero, zero_sub, abs_neg, add_comm] using abs_sub_le (S i) 0 (H i)
    · simp [ha, hi]
  linarith only [hb H hn, mul_le_mul_of_nonneg_left hd hl]

theorem rcca_weight {Ω : Type} [DecidableEq ι] (w : Ω → ℝ) (i : ι) (s : ι → Ω) (z : Ω) :
    rcIID w s * w z = rcIID w (Function.update s i z) * w (s i) := by
  have he : (∏ j ∈ univ.erase i, w (Function.update s i z j)) =
      ∏ j ∈ univ.erase i, w (s j) := by
    apply prod_congr rfl
    intro j hj
    rw [Function.update_of_ne (mem_erase.mp hj).1]
  unfold rcIID
  rw [← prod_erase_mul univ (fun j => w (s j)) (mem_univ i),
      ← prod_erase_mul univ (fun j => w (Function.update s i z j)) (mem_univ i),
      he, Function.update_self, mul_right_comm]

theorem rc_update [DecidableEq ι] (w : Ω → ℝ) (hw : RcLaw w) (i : ι) (g : (ι → Ω) → ℝ) :
    rcE (rcIID w) g =
      rcE (rcIID w) (fun s => rcE w (fun z => g (Function.update s i z))) := by
  let swap : (ι → Ω) × Ω → (ι → Ω) × Ω := fun p => (Function.update p.1 i p.2, p.1 i)
  have hinv : Function.Involutive swap := by
    intro p
    simp [swap]
  let e : (ι → Ω) × Ω ≃ (ι → Ω) × Ω := ⟨swap, swap, hinv, hinv⟩
  symm
  calc
    _ = ∑ s : ι → Ω, ∑ z, rcIID w s * w z * g (Function.update s i z) := by
      simp only [rcE, mul_sum, mul_assoc]
    _ = ∑ s : ι → Ω, ∑ z, rcIID w s * w z * g s := by
      rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
      refine Fintype.sum_equiv e _ _ ?_
      intro p
      exact congrArg (fun x => x * g (Function.update p.1 i p.2))
        (rcca_weight w i p.1 p.2)
    _ = rcE (rcIID w) g := by
      simp only [← sum_mul, ← mul_sum, hw.2, mul_one, rcE]

theorem rc_card_avg (ι : Type) [Fintype ι] {q : ℝ} (hq : 0 ≤ q) (hq1 : q ≤ 1) :
    rcE (rcBer q) (fun B : ι → Bool => ((univ.filter (fun i => B i = true)).card : ℝ)) =
      q * (Fintype.card ι : ℝ) := by
  have hi (i : ι) : rcE (rcBer q) (fun B : ι → Bool => if B i = true then 1 else 0) = q := by
    unfold rcBer
    rw [rc_update (rcCoin q) (rc_coin hq hq1) i]
    have hbit : rcE (rcCoin q) (fun z => if z = true then 1 else 0) = q := by
      simp [rcE, rcCoin]
    simp only [Function.update_self, hbit]
    rw [rcE, ← sum_mul, (rc_iid ι (rc_coin hq hq1)).2, one_mul]
  simp only [rcE, natCast_card_filter, mul_sum]
  rw [sum_comm]
  change (∑ i, rcE (rcBer q) (fun B : ι → Bool => if B i = true then 1 else 0)) = _
  simp only [hi, sum_const, card_univ, nsmul_eq_mul, mul_comm]


-- Count inclusions between the two layers restricted to the increasing event.
theorem rc_layer (F : Finset ι → Prop) (hf : ∀ A B, A ⊆ B → F A → F B)
    {m k : ℕ} (hm : m ≤ k) (hk : k ≤ Fintype.card ι) :
    ((univ.powersetCard m).filter F).card * (univ.powersetCard k : Finset (Finset ι)).card ≤
    ((univ.powersetCard k).filter F).card * (univ.powersetCard m : Finset (Finset ι)).card := by
  have hcount : ((univ.powersetCard m).filter F).card *
      (Fintype.card ι - m).choose (k - m) ≤ ((univ.powersetCard k).filter F).card * k.choose m := by
    apply Finset.card_mul_le_card_mul (fun A B : Finset ι => A ⊆ B)
    · intro A hA
      obtain ⟨hAm, hFA⟩ := mem_filter.mp hA
      obtain ⟨hu, he⟩ := mem_powersetCard.mp hAm
      have hc := card_filter_powersetCard_subset A univ k hu (he.trans_le hm)
      rw [card_univ, he] at hc
      rw [← hc]
      apply card_le_card
      intro B hB
      obtain ⟨hBk, hAB⟩ := mem_filter.mp hB
      exact (mem_bipartiteAbove _).mpr ⟨mem_filter.mpr ⟨hBk, hf A B hAB hFA⟩, hAB⟩
    · intro B hB
      have he := (mem_powersetCard.mp (mem_filter.mp hB).1).2
      have hc : (B.powersetCard m).card = k.choose m := by rw [card_powersetCard, he]
      rw [← hc]
      apply card_le_card
      intro A hA
      obtain ⟨hAm, hAB⟩ := (mem_bipartiteBelow _).mp hA
      exact mem_powersetCard.mpr ⟨hAB, (mem_powersetCard.mp (mem_filter.mp hAm).1).2⟩
  rw [card_powersetCard, card_powersetCard, card_univ]
  refine Nat.le_of_mul_le_mul_right ?_ (Nat.choose_pos (Nat.sub_le_sub_right hk m))
  rw [Nat.mul_right_comm, Nat.mul_assoc _ _ ((Fintype.card ι - m).choose (k - m)),
    ← Nat.choose_mul hm, ← Nat.mul_assoc, Nat.mul_right_comm _ ((Fintype.card ι).choose k)]
  exact Nat.mul_le_mul_right _ hcount


-- Each mask on a fixed layer has the same Bernoulli weight.
theorem rcmas_group (q : ℝ) (F : Finset ι → Prop) :
    rcPr (rcBer q) (fun B : ι → Bool => F (univ.filter (fun i => B i = true))) =
    ∑ k ∈ range (Fintype.card ι + 1),
      (((univ.powersetCard k).filter F).card : ℝ) * (q ^ k * (1 - q) ^ (Fintype.card ι - k)) := by
  rw [rcp_pr]
  calc
    _ = ∑ A ∈ (univ : Finset ι).powerset, if F A then rcBer q (rcFlags A) else 0 := by
      symm
      refine sum_bij' (fun A _ => rcFlags A) (fun B _ => univ.filter (fun i => B i = true))
        (fun _ _ => mem_univ _) (fun _ _ => mem_powerset.mpr (subset_univ _)) ?_ ?_ ?_
      · intro A _
        ext i
        simp [rcFlags]
      · intro B _
        funext i
        simp [rcFlags]
      · intro A _
        have h : univ.filter (fun i => rcFlags A i = true) = A := by
          ext i
          simp [rcFlags]
        rw [h]
    _ = _ := by
      rw [sum_powerset, card_univ]
      apply sum_congr rfl
      intro k _
      rw [← sum_filter, ← nsmul_eq_mul, ← sum_const]
      apply sum_congr rfl
      intro A hA
      have hc := (mem_powersetCard.mp (mem_filter.mp hA).1).2
      simp only [rcBer, rcIID, rcCoin, rcFlags, decide_eq_true_eq, prod_ite, prod_const,
        filter_mem_eq_inter, univ_inter, ← sdiff_eq_filter, card_sdiff_of_subset (subset_univ A),
        card_univ, hc]

theorem rcmas_transfer (F : Finset ι → Prop) (hf : ∀ A B, A ⊆ B → F A → F B)
    (m : ℕ) {q : ℝ} (hq : 0 ≤ q) (hq1 : q ≤ 1) :
    rcPr (rcBer q) (fun B : ι → Bool => m ≤ (univ.filter (fun i => B i = true)).card) *
      rcUniform m F ≤
    rcPr (rcBer q) (fun B : ι → Bool => F (univ.filter (fun i => B i = true))) := by
  rw [rcmas_group q (fun A : Finset ι => m ≤ A.card), rcmas_group, sum_mul]
  apply sum_le_sum
  intro k hk
  have hk' := Nat.le_of_lt_succ (mem_range.mp hk)
  rw [mul_right_comm _ _ (rcUniform m F)]
  refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (pow_nonneg hq _) (pow_nonneg (sub_nonneg.mpr hq1) _))
  rw [filter_congr_decidable (univ.powersetCard k) (fun A : Finset ι => m ≤ A.card)
    (fun _ => Classical.propDecidable _)]
  by_cases hmk : m ≤ k
  · rw [filter_true_of_mem (fun A hA => (mem_powersetCard.mp hA).2.symm ▸ hmk)]
    have hpos : 0 < ((univ.powersetCard m : Finset (Finset ι)).card : ℝ) := by
      rw [card_powersetCard, card_univ]
      exact_mod_cast Nat.choose_pos (hmk.trans hk')
    rw [rcUniform, ← mul_div_assoc, div_le_iff₀ hpos, mul_comm]
    exact_mod_cast rc_layer F hf hmk hk'
  · rw [filter_false_of_mem (fun A hA => by rw [(mem_powersetCard.mp hA).2]; exact hmk),
      card_empty, Nat.cast_zero, zero_mul]
    positivity

-- The mean and the deterministic upper bound already control the upper tail.
theorem rc_mass (F : Finset ι → Prop) (hf : ∀ A B, A ⊆ B → F A → F B)
    {m : ℕ} {q : ℝ} (hne : 0 < Fintype.card ι) (hq : 0 < q) (hq1 : q ≤ 1)
    (hm : (m : ℝ) ≤ q * (Fintype.card ι : ℝ) / 2) :
    (q / 2) * rcUniform m F ≤
      rcPr (rcBer q) (fun B : ι → Bool => F (univ.filter (fun i => B i = true))) := by
  refine le_trans ?_ (rcmas_transfer F hf m hq.le hq1)
  refine mul_le_mul_of_nonneg_right ?_ (by unfold rcUniform; positivity)
  let K (B : ι → Bool) := (univ.filter (fun i => B i = true)).card
  let D : ℝ := Fintype.card ι
  have hD : 0 < D := Nat.cast_pos.mpr hne
  have hw := rc_ber ι hq.le hq1
  have hmean : q * D ≤ (m : ℝ) + D * rcPr (rcBer q) (fun B => m ≤ K B) := by
    calc
      q * D = rcE (rcBer q) (fun B => (K B : ℝ)) := (rc_card_avg ι hq.le hq1).symm
      _ ≤ ∑ B, rcBer q B * ((m : ℝ) + D * (if m ≤ K B then 1 else 0)) := by
        apply sum_le_sum
        intro B _
        apply mul_le_mul_of_nonneg_left _ (hw.1 B)
        by_cases h : m ≤ K B
        · rw [ite_eq_left h, mul_one]
          have hK : K B ≤ Fintype.card ι := card_le_univ _
          have hKD : (K B : ℝ) ≤ D := Nat.cast_le.mpr hK
          exact hKD.trans (le_add_of_nonneg_left (Nat.cast_nonneg _))
        · rw [ite_eq_right h, mul_zero, add_zero]
          exact Nat.cast_le.mpr (le_of_not_ge h)
      _ = _ := by
        simp only [mul_add, sum_add_distrib, ← sum_mul, hw.2, one_mul, rcPr, rcE]
        rw [mul_sum]
        congr 1
        apply sum_congr rfl
        intro B _
        by_cases h : m ≤ K B <;> simp [h, mul_comm]
  change (m : ℝ) ≤ q * D / 2 at hm
  change q / 2 ≤ rcPr (rcBer q) (fun B => m ≤ K B)
  apply le_of_mul_le_mul_left _ hD
  linarith only [hmean, hm]

-- A Frobenius witness suffices, even when no maximizer for rcNuc is given.
theorem rcun_test (X : ι × κ → ℝ) :
    ∃ Z, RcSpec Z (1/2) ∧ Z ⬝ᵥ X = rcLen X / 2 := by
  by_cases h : X = 0
  · refine ⟨0, rc_spec_mono rc_spec_zero (by norm_num), ?_⟩
    rw [(rc_len_eq_zero X).mpr h, zero_dotProduct, zero_div]
  have hn := (rc_len_eq_zero X).not.mpr h
  have hp : 0 ≤ (rcLen X)⁻¹ / 2 := div_nonneg (inv_nonneg.mpr (rc_len_nn X)) (by norm_num)
  refine ⟨((rcLen X)⁻¹ / 2) • X, rc_spec_mono (rc_spec_smul (rc_spec_len X) _) ?_, ?_⟩
  · rw [abs_of_nonneg hp, div_mul_eq_mul_div, inv_mul_cancel₀ hn]
  · rw [smul_dotProduct, smul_eq_mul, ← rc_len_sq, sq, div_mul_eq_mul_div,
      ← mul_assoc, inv_mul_cancel₀ hn, one_mul]

theorem rcun_nuclear {P : Matrix (ι × κ) (ι × κ) ℝ} {L J W : ι × κ → ℝ} {a b : ℝ}
    (hg : RcGeom P L J a b) (hw : rcQ P W = W) (hs : RcSpec W (1/2)) (H : ι × κ → ℝ) :
    rcNuc L + (J + W) ⬝ᵥ H + rcLen (rcQ P H) / 2 ≤ rcNuc (L + H) := by
  obtain ⟨hp, _, hL, _, hn, _, hj⟩ := hg
  obtain ⟨Z, hz, he⟩ := rcun_test (rcQ P H)
  have ht := rc_le_nuc (hj (W + Z) (rc_spec_mono (rc_spec_add hs hz) (by norm_num))) (L + H)
  have h0 : rcQ P L = 0 := by rw [rcQ, hL, sub_self]
  rw [rc_q_add, hw, ← add_assoc, add_dotProduct, dotProduct_add, dotProduct_add,
    rc_q_dot hp Z L, h0, dotProduct_zero, rc_q_dot hp Z H, he] at ht
  have hwL : W ⬝ᵥ L = 0 := by
    rw [← hw, rc_q_dot hp, h0, dotProduct_zero]
  rw [add_dotProduct J W L, hwL, ← hn] at ht
  simpa using ht

theorem rcun_sparse (S H : ι → ℝ) (B z : ι → Bool) :
    rcOne (rcKeep S (rcSelect S B z)) + rcOne (rcMask (rcNot B) H) -
      rcNoise B z ⬝ᵥ H ≤ rcOne (rcKeep S (rcSelect S B z) - H) := by
  unfold rcOne dotProduct
  rw [← sum_add_distrib, ← sum_sub_distrib]
  apply sum_le_sum
  intro i _
  rw [Pi.sub_apply]
  cases hb : B i
  · simp [rcKeep, rcFlags, rcSelect, rcMask, rcNot, rcNoise, hb]
  · have he : |rcKeep S (rcSelect S B z) i| =
        rcSign (z i) * rcKeep S (rcSelect S B z) i := by
      cases hz : z i <;> by_cases hs : 0 ≤ S i <;>
        simp [rcKeep, rcFlags, rcSelect, rcMask, hb, hz, hs, rcSign,
          abs_of_nonneg, abs_of_neg, lt_of_not_ge]
    rw [he]
    have hn : rcMask (rcNot B) H i = 0 := by simp [rcMask, rcNot, hb]
    have hz : rcNoise B z i = rcSign (z i) := by simp [rcNoise, rcMask, hb]
    rw [hn, abs_zero, add_zero, hz, ← mul_sub]
    cases h : z i
    · rw [show rcSign false = -1 by simp [rcSign], neg_one_mul]
      exact neg_le_abs _
    · rw [show rcSign true = 1 by simp [rcSign], one_mul]
      exact le_abs_self _

theorem rcun_residual {Y : ι → ℝ} {l : ℝ} {B z : ι → Bool}
    (hr : rcLen (rcMask B Y - l • rcNoise B z) ≤ l/4)
    (hs : RcSmall (rcMask (rcNot B) Y) (l/2)) (H : ι → ℝ) :
    -(l/4) * rcLen (rcMask B H) - l/2 * rcOne (rcMask (rcNot B) H) ≤
      Y ⬝ᵥ H - l * (rcNoise B z ⬝ᵥ H) := by
  have hi := (abs_le.mp ((rc_cs _ (rcMask B H)).trans
    (mul_le_mul_of_nonneg_right hr (rc_len_nn _)))).1
  have ho := (abs_le.mp (rc_small_dot hs (rcMask (rcNot B) H))).1
  rw [← rc_mask_dot, rc_mask_sub, rc_mask_id, rc_mask_smul, rcNoise, rc_mask_id,
    sub_dotProduct, smul_dotProduct, smul_eq_mul] at hi
  rw [← rc_mask_dot, rc_mask_id] at ho
  have he := congrArg (fun X => X ⬝ᵥ H) (rc_mask_split B Y)
  rw [add_dotProduct] at he
  unfold rcNoise
  linarith only [hi, ho, he]

theorem rcun_strict {P : Matrix ι ι ℝ} {B : ι → Bool} (ha : RcAngle P B)
    {l : ℝ} (hl : 0 < l) (hl1 : l < 1) {H : ι → ℝ} (hh : H ≠ 0) :
    0 < rcLen (rcQ P H) / 2 - l/4 * rcLen (rcMask B H) +
      l/2 * rcOne (rcMask (rcNot B) H) := by
  have ht := rc_tri (rcMask B (P *ᵥ H)) (rcMask B (rcQ P H))
  have he : P *ᵥ H + rcQ P H = H := by rw [rcQ, add_sub_cancel]
  rw [← rc_mask_add, he] at ht
  have hu := rc_tri (rcMask B H) (rcMask (rcNot B) H)
  rw [rc_mask_split] at hu
  have hn := lt_of_le_of_ne (rc_len_nn H) (Ne.symm ((rc_len_eq_zero H).not.mpr hh))
  have hv : 0 < 2 * rcLen (rcQ P H) - rcLen (rcMask B H) +
      2 * rcOne (rcMask (rcNot B) H) := by
    linarith only [ht, hu, hn, ha H, rc_mask_len B (rcQ P H), rc_mask_len B H,
      rc_len_le_one (rcMask (rcNot B) H)]
  linarith only [mul_pos hl hv, mul_nonneg (sub_nonneg.mpr hl1.le) (rc_len_nn (rcQ P H))]

theorem rc_unique {P : Matrix (ι × κ) (ι × κ) ℝ} {L J : ι × κ → ℝ} {a b l : ℝ}
    (hg : RcGeom P L J a b) (hl : 0 < l) (hl1 : l < 1) {B z : ι × κ → Bool}
    (ha : RcAngle P B) (hd : RcDual P J l B z) (S : ι × κ → ℝ) :
    RcExact L (rcKeep S (rcSelect S B z)) l := by
  obtain ⟨W, hw, hs, hr, ho⟩ := hd
  intro H hh
  have hn := rcun_nuclear hg hw hs H
  have hp := mul_le_mul_of_nonneg_left (rcun_sparse S H B z) hl.le
  have hb := rcun_residual hr ho H
  have ht := rcun_strict ha hl hl1 hh
  linarith only [hn, hp, hb, ht]

theorem rc_law (ι : Type) [Fintype ι] [d : Fintype (ι → Bool)]
    {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) : RcLaw (rcBer p : (ι → Bool) → ℝ) := by
  have e := rc_ber ι hp hp1
  convert e using 1

theorem rc_mono2 {w : Ω → ℝ} {v : ν → ℝ} (hw : RcLaw w) (hv : RcLaw v)
    {F G : Ω → ν → Prop} (h : ∀ i j, F i j → G i j) : rcPr2 w v F ≤ rcPr2 w v G := by
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (rc_prob_mono hv (h i)) (hw.1 i)

theorem rc_census (S : ι → ℝ) (F : Finset ι → Prop)
    (hf : ∀ A B, A ⊆ B → F A → F B) {p : ℝ} {m : ℕ}
    (hne : 0 < Fintype.card ι) (hp : 0 < p) (hp1 : p ≤ 1)
    (hm : (m : ℝ) ≤ p/4 * (Fintype.card ι : ℝ)) :
    p/4 * rcUniform m F ≤ rcPr2 (rcBer p) (rcBer (1/2)) (fun B z => F (rcSelect S B z)) := by
  rw [rc_select, show p/4 = p/2/2 by ring]
  exact rc_mass F hf hne (by positivity) (by linarith) (by linarith)

theorem rc_conclude {P : Matrix (ι × κ) (ι × κ) ℝ} {L J : ι × κ → ℝ}
    {a b l p : ℝ} (hg : RcGeom P L J a b) (hl : 0 < l) (hl1 : l < 1)
    (S : ι × κ → ℝ) {m : ℕ} (hne : 0 < Fintype.card (ι × κ)) (hp : 0 < p) (hp1 : p ≤ 1)
    (hm : (m : ℝ) ≤ p/4 * (Fintype.card (ι × κ) : ℝ)) :
    p/4 * rcUniform m (fun A => ¬ RcExact L (rcKeep S A) l) ≤
      rcPr2 (rcBer p) (rcBer (1/2)) (fun B z => ¬ (RcAngle P B ∧ RcDual P J l B z)) := by
  let F := fun A => ¬ RcExact L (rcKeep S A) l
  refine le_trans (b := rcPr2 (rcBer p) (rcBer (1/2)) (fun B z => F (rcSelect S B z))) ?_ ?_
  · have e := rc_census S F (rc_bad_mono L S hl.le) hne hp hp1 hm
    convert e using 2
  · apply rc_mono2 (rc_law _ hp.le hp1) (rc_law _ (by norm_num) (by norm_num))
    rintro B z bad ⟨ha, hd⟩
    exact bad (rc_unique hg hl hl1 ha hd S)

theorem rcmt_coin (q p : ℝ) (y : Bool) :
    rcPr (fun x : Bool × Bool => rcCoin q x.1 * rcCoin p x.2)
      (fun x => (!(x.1) && x.2) = y) = rcCoin ((1-q)*p) y := by
  cases y <;> simp [rcp_pr, Fintype.sum_prod_type, rcCoin]
  ring

theorem rc_meet (q p : ℝ) (F : (ι → Bool) → Prop) :
    rcPr2 (rcBer q) (rcBer p) (fun A B => F (rcMeet A B)) =
      rcPr (rcBer ((1-q)*p)) F := by
  unfold rcPr2 rcPr rcBer
  rw [rc_joint (rcCoin q) (rcCoin p) (fun A B => if F (rcMeet A B) then 1 else 0)]
  exact rc_push (fun x : Bool × Bool => rcCoin q x.1 * rcCoin p x.2) (rcCoin ((1-q)*p))
    (fun _ x => !(x.1) && x.2) (fun _ => rcmt_coin q p) (fun B => if F B then 1 else 0)

theorem rc_pr_first {w : Ω → ℝ} {v : ν → ℝ} (hv : RcLaw v) (F : Ω → Prop) :
    rcPr2 w v (fun B _ => F B) = rcPr w F := by
  simp only [rcPr2, rcPr, rcE, ← sum_mul, hv.2, one_mul]

theorem rc_pr_both {w : Ω → ℝ} {v : ν → ℝ} (hw : RcLaw w) (hv : RcLaw v)
    (F G : Ω → ν → Prop) :
    rcPr2 w v (fun b z => F b z ∨ G b z) ≤ rcPr2 w v F + rcPr2 w v G := by
  unfold rcPr2 rcE
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro b _
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (rc_prob_or hv (F b) (G b)) (hw.1 b)

theorem rc_pr_cond {w : Ω → ℝ} {v : ν → ℝ} (hw : RcLaw w) (hv : RcLaw v)
    (F : Ω → Prop) (G : Ω → ν → Prop) {e : ℝ} (he : 0 ≤ e)
    (h : ∀ b, F b → rcPr v (G b) ≤ e) :
    rcPr2 w v G ≤ rcPr w (fun b => ¬ F b) + e := by
  have hconst : ∑ b, w b * e = e := by rw [← sum_mul, hw.2, one_mul]
  rw [rcPr, rcPr2]
  unfold rcE
  rw [← hconst, ← sum_add_distrib]
  apply sum_le_sum
  intro b _
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (hw.1 b)
  by_cases hb : F b
  · simpa [hb] using h b hb
  · simpa [hb] using (rc_prob_le_one hv (G b)).trans (le_add_of_nonneg_right he)


theorem rc_oper_bound {P : Matrix ι ι ℝ} {a : ℝ} {B : ι → Bool}
    (hp : RcProj P a) (ha : RcAngle P B) (x : ι → ℝ) :
    rcLen (rcOper P B x) ≤ rcLen x / 1024 := by
  let z := P *ᵥ rcMask B x
  have hm : rcMask B (P *ᵥ z) = rcOper P B x := by
    unfold z rcOper
    rw [rc_p_id hp]
  have hs := ha z
  rw [hm] at hs
  have hd : z ⬝ᵥ z = x ⬝ᵥ rcOper P B x := by
    unfold z rcOper
    rw [rc_p_dot hp, rc_p_id hp, rc_mask_dot]
  have hsq : rcLen z ^ 2 ≤ rcLen x * (rcLen z / 32) := by
    rw [rc_len_sq, hd]
    exact (le_abs_self _).trans ((rc_cs _ _).trans
      (mul_le_mul_of_nonneg_left hs (rc_len_nn x)))
  have hz : rcLen z ≤ rcLen x / 32 := by
    by_contra! h
    have hpos : 0 < rcLen z := lt_of_le_of_lt (div_nonneg (rc_len_nn x) (by positivity)) h
    linarith only [hsq, mul_lt_mul_of_pos_right h hpos]
  linarith only [hs, hz]

theorem rcso_lower {P : Matrix ι ι ℝ} {a : ℝ} {B : ι → Bool}
    (hp : RcProj P a) (ha : RcAngle P B) (x : ι → ℝ) :
    1023 * rcLen x ≤ 1024 * rcLen (x - rcOper P B x) := by
  have h := rc_tri (x - rcOper P B x) (rcOper P B x)
  rw [sub_add_cancel] at h
  linarith only [h, rc_oper_bound hp ha x]

theorem rc_solve {P : Matrix ι ι ℝ} {a : ℝ} {B : ι → Bool}
    (hp : RcProj P a) (ha : RcAngle P B) : ∃ T, RcSolve P B T := by
  let L : (ι → ℝ) →ₗ[ℝ] (ι → ℝ) :=
    { toFun := fun x => x - rcOper P B x
      map_add' := by
        intro x y
        unfold rcOper
        rw [rc_mask_add, Matrix.mulVec_add, rc_mask_add, add_sub_add_comm]
      map_smul' := by
        intro c x
        change c • x - rcOper P B (c • x) = c • (x - rcOper P B x)
        unfold rcOper
        rw [rc_mask_smul, Matrix.mulVec_smul, rc_mask_smul, smul_sub] }
  have hi : Function.Injective L := by
    intro x y hxy
    have he : L (x - y) = 0 := by rw [map_sub, hxy, sub_self]
    have hs : 1023 * rcLen (x - y) ≤ 1024 * rcLen (L (x - y)) := rcso_lower hp ha _
    rw [he, (rc_len_eq_zero 0).mpr rfl] at hs
    apply sub_eq_zero.mp
    apply (rc_len_eq_zero _).mp
    linarith only [hs, rc_len_nn (x - y)]
  have hsurj := LinearMap.surjective_of_injective hi
  exact ⟨fun x => (hsurj x).choose, fun x => (hsurj x).choose_spec⟩

theorem rc_solve_dot {P : Matrix ι ι ℝ} {a : ℝ} {B : ι → Bool}
    (hp : RcProj P a) {T : (ι → ℝ) → ι → ℝ} (ht : RcSolve P B T)
    (x y : ι → ℝ) : T x ⬝ᵥ y = x ⬝ᵥ T y := by
  calc
    _ = T x ⬝ᵥ (T y - rcOper P B (T y)) := by rw [ht y]
    _ = (T x - rcOper P B (T x)) ⬝ᵥ T y := by
      rw [dotProduct_sub, sub_dotProduct]
      unfold rcOper
      rw [rc_mask_dot B (P *ᵥ rcMask B (T x)) (T y), rc_p_dot hp, rc_mask_dot B (T x)]
    _ = x ⬝ᵥ T y := by rw [ht x]

theorem rc_solve_len {P : Matrix ι ι ℝ} {a : ℝ} {B : ι → Bool}
    (hp : RcProj P a) (ha : RcAngle P B) {T : (ι → ℝ) → ι → ℝ}
    (ht : RcSolve P B T) (x : ι → ℝ) : rcLen (T x) ≤ 2 * rcLen x := by
  have h := rcso_lower hp ha (T x)
  rw [ht x] at h
  linarith only [h, rc_len_nn x]

theorem rc_solve_diff {P : Matrix ι ι ℝ} {a : ℝ} {B : ι → Bool}
    (hp : RcProj P a) (ha : RcAngle P B) {T : (ι → ℝ) → ι → ℝ}
    (ht : RcSolve P B T) (x : ι → ℝ) : rcLen (T x - x) ≤ rcLen x / 1023 := by
  have hd : T x - x = rcOper P B (T x) :=
    (congrArg (fun y => T x - y) (ht x).symm).trans (sub_sub_cancel _ _)
  have h := rcso_lower hp ha (T x)
  rw [ht x] at h
  rw [hd]
  linarith only [h, rc_oper_bound hp ha (T x)]

theorem rcss_interpolate {P : Matrix ι ι ℝ} {B : ι → Bool}
    {T : (ι → ℝ) → ι → ℝ} (ht : RcSolve P B T) (z : ι → Bool) :
    rcMask B (rcQ P (T (rcNoise B z))) = rcNoise B z := by
  have h := ht (rcNoise B z)
  have hzero := congrArg (rcMask (rcNot B)) h
  rw [rc_mask_sub, rcOper, rc_mask_not, sub_zero, rcNoise, rc_mask_not] at hzero
  have hm := rc_mask_split B (T (rcNoise B z))
  have hz : rcMask (rcNot B) (T (rcNoise B z)) = 0 := hzero
  rw [hz, add_zero] at hm
  rw [rcOper, hm] at h
  rw [rcQ, rc_mask_sub, hm, h]

theorem rc_sparse_build {P : Matrix (ι × κ) (ι × κ) ℝ} {a s : ℝ}
    (hp : RcProj P a) (hc : ∀ Z c, 0 ≤ c → RcSpec Z c → RcSpec (rcQ P Z) c)
    {B z : ι × κ → Bool} {T : (ι × κ → ℝ) → ι × κ → ℝ}
    (ht : RcSolve P B T) (hs : 0 < s) (he : RcSpec (rcNoise B z) (s/16))
    (hr : RcSpec (T (rcNoise B z) - rcNoise B z) (s/16))
    (ho : RcSmall (rcMask (rcNot B) (rcQ P (T (rcNoise B z)))) (1/4)) :
    RcSparse P s⁻¹ B z := by
  refine ⟨s⁻¹ • rcQ P (T (rcNoise B z)), ?_, ?_, ?_, ?_⟩
  · rw [rc_q_smul, rc_q_id hp]
  · have h := rc_spec_add hr he
    rw [sub_add_cancel] at h
    apply rc_spec_mono (rc_spec_smul (hc _ _ (by positivity) h) s⁻¹)
    rw [abs_of_pos (inv_pos.mpr hs), ← mul_two, div_eq_mul_inv, ← mul_assoc,
      ← mul_assoc, inv_mul_cancel₀ hs.ne']
    norm_num
  · rw [rc_mask_smul, rcss_interpolate ht]
  · rw [rc_mask_smul]
    have h := rc_small_smul ho s⁻¹
    rw [abs_of_pos (inv_pos.mpr hs), mul_one_div] at h
    exact h

theorem rc_dual_build {P : Matrix (ι × κ) (ι × κ) ℝ} {J : ι × κ → ℝ}
    {l : ℝ} {B z : ι × κ → Bool} (hl : 0 < l) (hg : RcGolf P J l B)
    (hw : RcSparse P l B z) : RcDual P J l B z := by
  obtain ⟨U, hu, hsu, hbu, hou⟩ := hg
  obtain ⟨V, hv, hsv, hbv, hov⟩ := hw
  refine ⟨U + V, ?_, ?_, ?_, ?_⟩
  · rw [rc_q_add, hu, hv]
  · exact rc_spec_mono (rc_spec_add hsu hsv) (by norm_num)
  · rw [← add_assoc, rc_mask_add, hbv, add_sub_cancel_right]
    exact hbu
  · rw [← add_assoc, rc_mask_add]
    intro i
    refine (rc_small_add hou hov i).trans ?_
    rw [div_eq_mul_inv, div_eq_mul_inv, ← mul_add]
    exact mul_le_mul_of_nonneg_left (by norm_num) hl.le

theorem rcfin_len {x : ι → ℝ} {b d : ℝ} (hb : 0 < b) (hd : 0 < d)
    (hsize : (Fintype.card ι : ℝ) ≤ d ^ 2) (hx : RcSmall x (b / d)) :
    rcLen x ≤ b := by
  apply le_of_sq_le_sq _ hb.le
  rw [rc_len_sq]
  calc
    x ⬝ᵥ x ≤ ∑ _i : ι, (b / d) ^ 2 := by
      apply Finset.sum_le_sum
      intro i _
      simpa only [sq_abs, ← sq] using pow_le_pow_left₀ (abs_nonneg _) (hx i) 2
    _ = (Fintype.card ι : ℝ) * (b / d) ^ 2 := by simp
    _ ≤ d ^ 2 * (b / d) ^ 2 := mul_le_mul_of_nonneg_right hsize (sq_nonneg _)
    _ = b ^ 2 := by rw [← mul_pow, mul_div_cancel₀ _ hd.ne']

theorem rc_golf_build {P : Matrix (ι × κ) (ι × κ) ℝ} {J : ι × κ → ℝ}
    {a q b s : ℝ} {j : ℕ} {B : ι × κ → Bool}
    (hp : RcProj P a) (hs : 0 < s) (hb : 0 < b)
    (hsize : (Fintype.card (ι × κ) : ℝ) ≤ (4 ^ j : ℝ) ^ 2)
    (h1 : 64 * s * b / q ≤ 1 / 4) (h2 : 2 * b / q ≤ s⁻¹ / 8) (h3 : b ≤ s⁻¹ / 8)
    (hr : RcRun P J q b s j B) : RcGolf P J s⁻¹ B := by
  obtain ⟨Y, hy, hw, hY, hx⟩ := hr
  refine ⟨rcQ P Y, rc_q_id hp Y, rc_spec_mono hw h1, ?_⟩
  rw [rcQ, ← add_sub_assoc, add_comm J Y, add_sub_assoc]
  constructor
  · rw [rc_mask_add, hy, zero_add]
    apply (rc_mask_len _ _).trans
    apply (rcfin_len hb (by positivity) hsize hx).trans
    linarith only [hb, h3]
  · apply rc_mask_bound _ (by positivity)
    intro i
    have he : b / 4 ^ j ≤ b := div_le_self hb.le (one_le_pow₀ (by norm_num))
    exact (rc_small_add hY hx i).trans (by linarith only [h2, h3, he])

theorem rc_size (ι κ : Type) [Fintype ι] [Fintype κ] {n t : ℝ}
    (hi : (Fintype.card ι : ℝ) ≤ n) (hk : (Fintype.card κ : ℝ) ≤ n)
    (hn : 8 ≤ n) (ht : t = Real.log n) {j : ℕ} (hj : 2 * t ≤ (j : ℝ)) :
    (Fintype.card (ι × κ) : ℝ) ≤ (4 ^ j : ℝ) ^ 2 := by
  have hn' : 0 < n := by linarith
  have h4 : 1 / 2 ≤ Real.log 4 := by
    exact le_trans (by norm_num) (Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 4))
  have hn4 : n ≤ 4 ^ j := by
    apply (Real.log_le_log_iff hn' (by positivity)).mp
    rw [Real.log_pow, ← ht]
    exact le_trans (by linarith only [hj])
      (mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg j))
  rw [Fintype.card_prod, Nat.cast_mul, sq]
  exact mul_le_mul (hi.trans hn4) (hk.trans hn4) (by positivity) (by positivity)


theorem rc_num_pos : 0 < rcP ∧ rcP ≤ 1 / 262144 := by
  refine ⟨Real.exp_pos _, ?_⟩
  rw [rcP, Real.exp_neg, ← one_div]
  exact one_div_le_one_div_of_le (by norm_num) (by linarith only [Real.add_one_le_exp 262144])

theorem rc_j {t : ℝ} (ht : 1 ≤ t) : 2 * t ≤ (rcJ t : ℝ) ∧ (rcJ t : ℝ) ≤ 4 * t := by
  have hc := Nat.ceil_lt_add_one (show 0 ≤ t by linarith)
  simp only [rcJ, Nat.cast_mul, Nat.cast_ofNat]
  constructor <;> linarith only [ht, hc, Nat.le_ceil t]

theorem rc_rate {t : ℝ} (ht : 1 ≤ t) :
    0 < rcRate t ∧ rcRate t ≤ 1 ∧ (1 - rcRate t) ^ rcJ t = rcP ∧ 1 ≤ 8 * t * rcRate t := by
  obtain ⟨hlo, hhi⟩ := rc_j ht
  have hj : 0 < (rcJ t : ℝ) := by linarith only [ht, hlo]
  have hr : 0 < rcRate t := sub_pos.mpr (Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos
    (by norm_num : (-262144 : ℝ) < 0) hj))
  have hr' : rcRate t ≤ 1 := sub_le_self _ (Real.exp_pos _).le
  have hp : (1 - rcRate t) ^ rcJ t = rcP := by
    rw [rcRate, sub_sub_cancel, ← Real.exp_nat_mul, mul_div_cancel₀ _ hj.ne', rcP]
  refine ⟨hr, hr', hp, ?_⟩
  -- Bernoulli's inequality gives 1 - rcP ≤ J * rate.
  have hb := one_add_mul_sub_le_pow (show -1 ≤ 1 - rcRate t by linarith only [hr']) (rcJ t)
  rw [hp] at hb
  linarith only [hb, rc_num_pos.2, mul_le_mul_of_nonneg_right hhi hr.le]

theorem rc_num_a {t : ℝ} (ht : 1 ≤ t) :
    0 < rcAlpha t ∧ 20 * t ≤ rcRate t / (128 * rcAlpha t) := by
  have ht0 : 0 < t := by linarith
  have ha : 0 < rcAlpha t := by unfold rcAlpha; positivity
  refine ⟨ha, (le_div_iff₀ (by positivity : 0 < 128 * rcAlpha t)).mpr ?_⟩
  rw [rcAlpha, ← mul_div_assoc, mul_one, ← mul_div_assoc,
    div_le_iff₀ (by positivity : 0 < 549755813888 * t ^ 2)]
  linarith only [ht0, mul_le_mul_of_nonneg_left (rc_rate ht).2.2.2 ht0.le]

theorem rc_num_k {t : ℝ} (ht : 1 ≤ t) :
    0 < 10 * rcJ t ∧ 20 * t ≤ ((10 * rcJ t : ℕ) : ℝ) ∧
      rcP + 3 * Real.sqrt (((10 * rcJ t : ℕ) : ℝ) * rcAlpha t) ≤ (1 / 32 : ℝ) ^ 2 := by
  obtain ⟨hlo, hhi⟩ := rc_j ht
  have ht0 : 0 < t := by linarith only [ht]
  have hk : 20 * t ≤ ((10 * rcJ t : ℕ) : ℝ) := by
    rw [Nat.cast_mul, Nat.cast_ofNat]
    linarith only [hlo]
  refine ⟨Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) hk), hk, ?_⟩
  have hs : Real.sqrt (((10 * rcJ t : ℕ) : ℝ) * rcAlpha t) ≤ 1 / 4096 := by
    refine Real.sqrt_le_iff.mpr ⟨by norm_num, ?_⟩
    rw [Nat.cast_mul, Nat.cast_ofNat, rcAlpha, ← mul_div_assoc, mul_one,
      div_le_iff₀ (by positivity : 0 < 549755813888 * t ^ 2)]
    linarith only [hhi, ht0, mul_le_mul_of_nonneg_left ht ht0.le]
  linarith only [hs, rc_num_pos.2]

theorem rc_num_geom (ι κ : Type) [Fintype ι] [Fintype κ] {s t d r : ℝ}
    (hi : 0 < Fintype.card ι) (hj : 0 < Fintype.card κ) (hs : 0 < s)
    (hsn : s ^ 2 = rcLong ι κ) (ht : 1 ≤ t) (hd : d = rcShort ι κ)
    (hr : 0 ≤ r) (hrank : r * t ^ 2 ≤ rcRank * d) :
    r / (Fintype.card ι : ℝ) + r / (Fintype.card κ : ℝ) ≤ rcAlpha t ∧
    Real.sqrt (r / ((Fintype.card ι : ℝ) * (Fintype.card κ : ℝ))) ≤ rcU s t := by
  have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ht
  have hd0 : 0 < d := by
    rw [hd, rcShort]
    exact lt_min (Nat.cast_pos.mpr hi) (Nat.cast_pos.mpr hj)
  have hratio : r / d ≤ rcRank / t ^ 2 :=
    (div_le_div_iff₀ hd0 (sq_pos_of_pos ht0)).mpr hrank
  constructor
  · have hleft : d ≤ (Fintype.card ι : ℝ) := hd.le.trans (min_le_left _ _)
    have hright : d ≤ (Fintype.card κ : ℝ) := hd.le.trans (min_le_right _ _)
    calc
      _ ≤ rcRank / t ^ 2 + rcRank / t ^ 2 :=
        add_le_add ((div_le_div_of_nonneg_left hr hd0 hleft).trans hratio)
          ((div_le_div_of_nonneg_left hr hd0 hright).trans hratio)
      _ = rcAlpha t := by
        unfold rcRank rcAlpha
        rw [← add_div, div_mul_eq_div_div]
        ring
  · have hprod : d * s ^ 2 = (Fintype.card ι : ℝ) * (Fintype.card κ : ℝ) := by
      rw [hd, hsn, rcLong, rcShort, min_mul_max]
    apply (Real.sqrt_le_left (by unfold rcU; positivity)).mpr
    rw [← hprod, div_mul_eq_div_div]
    calc
      _ ≤ rcRank / t ^ 2 / s ^ 2 := div_le_div_of_nonneg_right hratio (sq_nonneg s)
      _ = rcU s t ^ 2 := by
        unfold rcRank rcU
        rw [← div_mul_eq_div_div, ← div_mul_eq_div_div, div_pow, one_pow]
        congr 1
        ring

theorem rc_num_run {s t q : ℝ} (hs : 0 < s) (ht : 1 ≤ t) (hq : 0 < q)
    (hbig : 1 ≤ 8 * t * q) :
    0 < rcU s t ∧ 64 * s * rcU s t / q ≤ 1 / 4 ∧
    2 * rcU s t / q ≤ s⁻¹ / 8 ∧ rcU s t ≤ s⁻¹ / 8 := by
  have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ht
  have hstq := mul_le_mul_of_nonneg_left hbig hs.le
  unfold rcU
  refine ⟨by positivity, ?_, ?_, ?_⟩
  · rw [← mul_div_assoc, ← div_mul_eq_div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [hs, hstq]
  · rw [← mul_div_assoc, ← div_mul_eq_div_div, ← one_div, ← div_mul_eq_div_div,
      div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [hs, hstq]
  · rw [← one_div, ← div_mul_eq_div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [hs, mul_le_mul_of_nonneg_left ht hs.le]


theorem rcer_count {m : ℕ} {n : ℝ} (hm : (m : ℝ) ≤ n) :
    (5 : ℝ)^m ≤ Real.exp (2*n) := by
  have h5 : 5 ≤ Real.exp 2 := by
    linarith [Real.quadratic_le_exp_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num)]
  refine (pow_le_pow_left₀ (by norm_num) h5 m).trans ?_
  rw [← Real.exp_nat_mul]
  exact Real.exp_le_exp.mpr (by linarith)

theorem rcer_decay {n : ℝ} (hn : 0 < n) (k : ℕ) :
    Real.exp (-n) ≤ (Nat.factorial k : ℝ) / n^k := by
  have hf : (0 : ℝ) < Nat.factorial k := by exact_mod_cast Nat.factorial_pos k
  rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos n) (pow_pos hn k)]
  rw [one_mul, mul_comm (Nat.factorial k : ℝ)]
  exact (div_le_iff₀ hf).mp (Real.pow_div_factorial_le_exp n hn.le k)

theorem rcer_matrix (ι κ : Type) [Fintype ι] [Fintype κ] {n s : ℝ}
    (hi : (Fintype.card ι : ℝ) ≤ n) (hj : (Fintype.card κ : ℝ) ≤ n)
    (hn : 0 < n) (hs : s^2 = n) :
    rcErrM ι κ s ≤ 2 * (Nat.factorial 12 : ℝ) / n^12 := by
  rw [rcErrM, hs]
  calc
    _ ≤ Real.exp (2*n) * Real.exp (2*n) * (2 * Real.exp (-(8*n))) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul (rcer_count hi) (rcer_count hj) (by positivity) (Real.exp_pos _).le)
        (by positivity)
    _ = 2 * Real.exp (2*n + 2*n + -(8*n)) := by rw [Real.exp_add, Real.exp_add]; ring
    _ ≤ 2 * Real.exp (-n) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by norm_num)
    _ ≤ _ := by
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (rcer_decay hn 12) (by norm_num)

theorem rcer_vector (ι κ : Type) [Fintype ι] [Fintype κ] {n : ℝ}
    (hi : (Fintype.card ι : ℝ) ≤ n) (hj : (Fintype.card κ : ℝ) ≤ n)
    (hn : 1 ≤ n) :
    rcErrV (ι × κ) (Real.log n) ≤ 2 / n^12 := by
  have hpos : 0 < n := by linarith
  have he : Real.exp (-(20 * Real.log n)) ≤ (n^14)⁻¹ := by
    have h14 : Real.exp (14 * Real.log n) = n^14 := by
      simpa only [Nat.cast_ofNat, Real.exp_log hpos] using Real.exp_nat_mul (Real.log n) 14
    rw [← h14, ← Real.exp_neg]
    exact Real.exp_le_exp.mpr (by linarith [Real.log_nonneg hn])
  rw [rcErrV, Fintype.card_prod, Nat.cast_mul]
  calc
    _ ≤ (n*n) * (2 * (n^14)⁻¹) := mul_le_mul
      (mul_le_mul hi hj (by positivity) hpos.le)
      (mul_le_mul_of_nonneg_left he (by norm_num)) (by positivity) (by positivity)
    _ = _ := by field_simp

theorem rc_num_err (ι κ : Type) [Fintype ι] [Fintype κ] {n s t : ℝ}
    (hi : (Fintype.card ι : ℝ) ≤ n) (hj : (Fintype.card κ : ℝ) ≤ n)
    (hn : 8 ≤ n) (hs : s^2 = n) (ht : t = Real.log n) {j : ℕ} (hjc : (j:ℝ) ≤ 4*t) :
    ((j : ℝ)+4) * (rcErrV (ι × κ) t + rcErrM ι κ s) ≤
      ((16 : ℝ) + 16 * (Nat.factorial 12 : ℝ)) / n^10 := by
  subst t
  have hpos : 0 < n := by linarith
  have hj' : (j : ℝ) + 4 ≤ 8*n^2 := by nlinarith [Real.log_le_self hpos.le]
  have hv := rcer_vector ι κ hi hj (by linarith)
  have hm := rcer_matrix ι κ hi hj hpos hs
  refine (mul_le_mul hj' (add_le_add hv hm) ?_ (by positivity)).trans (le_of_eq ?_)
  · unfold rcErrV rcErrM
    positivity
  · field_simp
    ring

-- Take the union only after each unconditional bound has been proved.
-- In particular we never condition the individual golfing steps on B.
theorem rc_join {P : Matrix (ι × κ) (ι × κ) ℝ} {L M : ι × κ → ℝ}
    {s t n : ℝ} (hi : (Fintype.card ι : ℝ) ≤ n) (hj : (Fintype.card κ : ℝ) ≤ n)
    (hn : 8 ≤ n) (hs : 0 < s) (hsn : s^2 = n) (ht : t = Real.log n) (ht1 : 1 ≤ t)
    (hg : RcGeom P L M (rcAlpha t) (rcU s t))
    (angle : rcPr (rcBer rcP) (fun B => ¬ RcAngle P B) ≤ rcErrV (ι × κ) t)
    (run : rcPr (rcBer ((1-rcRate t)^rcJ t))
      (fun B => ¬ RcRun P M (rcRate t) (rcU s t) s (rcJ t) B) ≤
        (rcJ t : ℝ) * (rcErrV (ι × κ) t + rcErrM ι κ s))
    (sparse : rcPr2 (rcBer rcP) (rcBer (1/2))
        (fun B z => RcAngle P B ∧ ¬ RcSparse P s⁻¹ B z) ≤
        rcErrV (ι × κ) t + 2 * rcErrM ι κ s) :
    rcPr2 (rcBer rcP) (rcBer (1/2)) (fun B z => ¬ (RcAngle P B ∧ RcDual P M s⁻¹ B z)) ≤
      ((16 : ℝ) + 16 * (Nat.factorial 12 : ℝ)) / n^10 := by
  obtain ⟨hq, _, he, hbig⟩ := rc_rate ht1
  rw [he] at run
  obtain ⟨hb, h1, h2, h3⟩ := rc_num_run hs ht1 hq hbig
  have hsize := rc_size ι κ hi hj hn ht (rc_j ht1).1
  have law := rc_law (ι × κ) rc_num_pos.1.le (by linarith only [rc_num_pos.2])
  have fair := rc_law (ι × κ) (p := 1/2) (by norm_num) (by norm_num)
  let F := fun B => ¬ RcAngle P B
  let G := fun B => ¬ RcRun P M (rcRate t) (rcU s t) s (rcJ t) B
  let H := fun B z => RcAngle P B ∧ ¬ RcSparse P s⁻¹ B z
  refine le_trans (rc_mono2 law fair (G := fun B z => (F B ∨ G B) ∨ H B z) ?_) ?_
  · intro B z h
    by_cases ha : RcAngle P B
    · by_cases hy : RcRun P M (rcRate t) (rcU s t) s (rcJ t) B
      · right
        exact ⟨ha, fun hw => h ⟨ha, rc_dual_build (inv_pos.mpr hs)
          (rc_golf_build hg.1 hs hb hsize h1 h2 h3 hy) hw⟩⟩
      · exact .inl (.inr hy)
    · exact .inl (.inl ha)
  · refine (rc_pr_both law fair (fun B _ => F B ∨ G B) H).trans ?_
    rw [rc_pr_first fair (fun B => F B ∨ G B)]
    refine (add_le_add (rc_prob_or law F G) sparse).trans ?_
    refine (add_le_add (add_le_add angle run) le_rfl).trans ?_
    apply le_trans _ (rc_num_err ι κ hi hj hn hsn ht (rc_j ht1).2)
    have hV : 0 ≤ rcErrV (ι × κ) t := by unfold rcErrV; positivity
    have hM : 0 ≤ rcErrM ι κ s := by unfold rcErrM; positivity
    linarith only [hV, hM]


theorem rcodd_pair (a d : ℝ) (i k : ℕ) :
    a ^ i * d ^ k + d ^ i * a ^ k ≤ |a| ^ (i + k) + |d| ^ (i + k) := by
  have h : 0 ≤ (|a| ^ i - |d| ^ i) * (|a| ^ k - |d| ^ k) := by
    rcases le_total |d| |a| with hda | had
    · exact mul_nonneg
        (sub_nonneg.mpr (pow_le_pow_left₀ (abs_nonneg d) hda i))
        (sub_nonneg.mpr (pow_le_pow_left₀ (abs_nonneg d) hda k))
    · exact mul_nonneg_of_nonpos_of_nonpos
        (sub_nonpos.mpr (pow_le_pow_left₀ (abs_nonneg a) had i))
        (sub_nonpos.mpr (pow_le_pow_left₀ (abs_nonneg a) had k))
  refine (add_le_add (le_abs_self _) (le_abs_self _)).trans ?_
  simp only [abs_mul, abs_pow, pow_add]
  linarith only [h]

theorem rc_odd (a d : ℝ) (j : ℕ) :
    2 * ((a - d) * (a ^ (2 * j + 1) - d ^ (2 * j + 1))) ≤
      (2 * (j : ℝ) + 1) * ((a - d) ^ 2 * (a ^ (2 * j) + d ^ (2 * j))) := by
  have hs : (∑ i ∈ range (2 * j + 1),
      (a ^ i * d ^ (2 * j + 1 - 1 - i) + d ^ i * a ^ (2 * j + 1 - 1 - i))) ≤
      ∑ _i ∈ range (2 * j + 1), (a ^ (2 * j) + d ^ (2 * j)) := by
    apply sum_le_sum
    intro i hi
    have h := rcodd_pair a d i (2 * j - i)
    rw [Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hi)),
      pow_abs_two_mul, pow_abs_two_mul] at h
    exact h
  rw [sum_add_distrib, ← geom_sum₂_comm a d (2 * j + 1), ← two_mul,
    sum_const, card_range, nsmul_eq_mul] at hs
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at hs
  rw [← geom_sum₂_mul a d (2 * j + 1)]
  convert mul_le_mul_of_nonneg_left hs (sq_nonneg (a - d)) using 1 <;> ring


theorem rc_eigen [DecidableEq ι] (S : Matrix ι ι ℝ) (hs : Sᵀ = S) :
    ∃ (Q : Matrix ι ι ℝ) (d : ι → ℝ), Qᵀ * Q = 1 ∧ Q * Qᵀ = 1 ∧
      S * Q = Q * Matrix.diagonal d := by
  have h : S.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, hs]
  refine ⟨h.eigenvectorUnitary, RCLike.ofReal ∘ h.eigenvalues, ?_, ?_, ?_⟩
  · rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact h.eigenvectorUnitary.property.1
  · rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact h.eigenvectorUnitary.property.2
  · conv_lhs => lhs; rw [h.spectral_theorem, Unitary.conjStarAlgAut_apply]
    rw [mul_assoc, Unitary.coe_star_mul_self, mul_one]

theorem rc_epow [DecidableEq ι] {S Q : Matrix ι ι ℝ} {d : ι → ℝ}
    (he : S * Q = Q * Matrix.diagonal d) (j : ℕ) :
    S ^ j * Q = Q * Matrix.diagonal (fun i => d i ^ j) := by
  have h : SemiconjBy Q (Matrix.diagonal d) S := he.symm
  have hj : Q * Matrix.diagonal d ^ j = S ^ j * Q := h.pow_right j
  rw [Matrix.diagonal_pow] at hj
  exact hj.symm

theorem rcgap_cross [DecidableEq ι] {Q R F : Matrix ι ι ℝ}
    (hQ : Q * Qᵀ = 1) (hR : R * Rᵀ = 1) (hF : Fᵀ = F) (G : Matrix ι ι ℝ) :
    Matrix.trace (F * G) =
      ∑ i, ∑ k, (Qᵀ * F * R) i k * (Qᵀ * G * R) i k := by
  calc
    _ = Matrix.trace ((Qᵀ * F * R)ᵀ * (Qᵀ * G * R)) := by
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hF]
      simp only [mul_assoc]
      rw [← mul_assoc Q Qᵀ, hQ, one_mul, Matrix.trace_mul_comm Rᵀ,
        mul_assoc, mul_assoc, hR, mul_one]
    _ = _ := by
      rw [Finset.sum_comm]
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]

theorem rcgap_diff [DecidableEq ι] {Q R T S : Matrix ι ι ℝ} {a d : ι → ℝ}
    (ht : Qᵀ * T = Matrix.diagonal a * Qᵀ) (hs : S * R = R * Matrix.diagonal d)
    (i k : ι) : (Qᵀ * (T - S) * R) i k = (a i - d k) * (Qᵀ * R) i k := by
  rw [mul_sub, sub_mul, ht, mul_assoc, mul_assoc Qᵀ S, hs, ← mul_assoc Qᵀ R,
    Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, sub_mul, mul_comm (d k)]

theorem rcgap_sum [DecidableEq ι] {Q R T S : Matrix ι ι ℝ} {a d : ι → ℝ}
    (ht : Qᵀ * T = Matrix.diagonal a * Qᵀ) (hs : S * R = R * Matrix.diagonal d)
    (F : Matrix ι ι ℝ) (i k : ι) :
    (Qᵀ * (T * F + F * S) * R) i k = (a i + d k) * (Qᵀ * F * R) i k := by
  rw [mul_add, add_mul, ← mul_assoc Qᵀ T, ht, mul_assoc (Matrix.diagonal a) Qᵀ,
    mul_assoc (Matrix.diagonal a), ← mul_assoc Qᵀ F, mul_assoc _ S R, hs,
    ← mul_assoc _ R (Matrix.diagonal d), Matrix.add_apply, Matrix.diagonal_mul,
    Matrix.mul_diagonal, add_mul, mul_comm (d k)]

theorem rcgap_cycle [DecidableEq ι] (F T S : Matrix ι ι ℝ) :
    Matrix.trace (F ^ 2 * (T + S)) = Matrix.trace (F * (T * F + F * S)) := by
  rw [pow_two, mul_add, mul_add F, ← mul_assoc F T F, Matrix.trace_add, Matrix.trace_add,
    Matrix.trace_mul_cycle F T F, mul_assoc F F S]

theorem rc_gap [DecidableEq ι] (U V : Matrix ι ι ℝ) (hu : Uᵀ = U) (hv : Vᵀ = V) (j : ℕ) :
    2 * Matrix.trace ((U - V) * (U ^ (2 * j + 1) - V ^ (2 * j + 1))) ≤
      (2 * (j : ℝ) + 1) * Matrix.trace ((U - V) ^ 2 * (U ^ (2 * j) + V ^ (2 * j))) := by
  obtain ⟨Q, a, _, hQ, ha⟩ := rc_eigen U hu
  obtain ⟨R, d, _, hR, hd⟩ := rc_eigen V hv
  have hF : (U - V)ᵀ = U - V := by rw [Matrix.transpose_sub, hu, hv]
  have ht (n : ℕ) : Qᵀ * U ^ n = Matrix.diagonal (fun i => a i ^ n) * Qᵀ := by
    simpa only [Matrix.transpose_mul, Matrix.transpose_pow, hu, Matrix.diagonal_transpose]
      using congrArg Matrix.transpose (rc_epow ha n)
  have ha' : Qᵀ * U = Matrix.diagonal a * Qᵀ := by
    simpa only [pow_one] using ht 1
  rw [rcgap_cycle, rcgap_cross hQ hR hF, rcgap_cross hQ hR hF]
  simp only [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro k _
  rw [rcgap_sum (ht (2 * j)) (rc_epow hd (2 * j)),
    rcgap_diff (ht (2 * j + 1)) (rc_epow hd (2 * j + 1)), rcgap_diff ha' hd]
  convert mul_le_mul_of_nonneg_right (rc_odd (a i) (d k) j) (sq_nonneg ((Qᵀ * R) i k))
    using 1 <;> ring

theorem rcts_cols (T : Matrix ι ι ℝ) :
    Matrix.trace (Tᵀ * T) = ∑ l, rcLen (T.col l) ^ 2 := by
  simp_rw [rc_len_sq]
  rfl

theorem rcts_sq_cols [DecidableEq ι] (A T : Matrix ι ι ℝ) (hA : Aᵀ = A) :
    Matrix.trace (A ^ 2 * (T * Tᵀ)) = ∑ l, rcLen (A *ᵥ T.col l) ^ 2 := by
  calc
    _ = Matrix.trace ((A * T)ᵀ * (A * T)) := by
      rw [pow_two, Matrix.trace_mul_cycle', Matrix.transpose_mul, hA]
      simp only [Matrix.mul_assoc]
    _ = _ := rcts_cols (A * T)

theorem rc_trace_sq [DecidableEq ι] (A : κ → Matrix ι ι ℝ) (S : Matrix ι ι ℝ)
    (hA : ∀ i, (A i)ᵀ = A i) (hs : Sᵀ = S) {a : ℝ}
    (bound : ∀ x : ι → ℝ, ∑ i, rcLen (A i *ᵥ x) ^ 2 ≤ a * rcLen x ^ 2) (j : ℕ) :
    (∀ i, 0 ≤ Matrix.trace (A i ^ 2 * S ^ (2*j))) ∧
    (∑ i, Matrix.trace (A i ^ 2 * S ^ (2*j))) ≤ a * Matrix.trace (S ^ (2*j)) := by
  let T := S ^ j
  have ht : S ^ (2*j) = T * Tᵀ := by
    dsimp [T]
    rw [two_mul, pow_add, Matrix.transpose_pow, hs]
  have cols (i : κ) := rcts_sq_cols (A i) T (hA i)
  simp only [ht, cols]
  constructor
  · intro i
    exact Finset.sum_nonneg fun l _ => sq_nonneg _
  · rw [Finset.sum_comm, Matrix.trace_mul_comm T Tᵀ, rcts_cols, Finset.mul_sum]
    exact Finset.sum_le_sum fun l _ => bound (T.col l)

theorem rctw_trace [DecidableEq ι] {S Q : Matrix ι ι ℝ} {d : ι → ℝ}
    (hL : Qᵀ * Q = 1) (hR : Q * Qᵀ = 1) (he : S * Q = Q * Matrix.diagonal d)
    (k : ℕ) : Matrix.trace (S ^ (2 * k)) = ∑ i, (d i ^ 2) ^ k := by
  calc
    _ = Matrix.trace (S ^ (2 * k) * Q * Qᵀ) := by
      rw [Matrix.mul_assoc, hR, Matrix.mul_one]
    _ = _ := by
      rw [rc_epow he, Matrix.trace_mul_cycle, hL, Matrix.one_mul, Matrix.trace_diagonal]
      simp only [pow_mul]

theorem rctw_len [DecidableEq ι] {Q : Matrix ι ι ℝ} (hL : Qᵀ * Q = 1) (y : ι → ℝ) :
    rcLen (Q *ᵥ y) ^ 2 = rcLen y ^ 2 := by
  rw [rc_len_sq, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
    Matrix.mulVec_mulVec, hL, Matrix.one_mulVec, rc_len_sq]

theorem rc_trace_nonneg [DecidableEq ι] (S : Matrix ι ι ℝ) (hs : Sᵀ = S) (k : ℕ) :
    0 ≤ Matrix.trace (S ^ (2 * k)) := by
  obtain ⟨Q, d, hL, hR, he⟩ := rc_eigen S hs
  rw [rctw_trace hL hR he]
  exact Finset.sum_nonneg fun i _ => pow_nonneg (sq_nonneg (d i)) k

theorem rc_trace_witness [DecidableEq ι] (S : Matrix ι ι ℝ) (hs : Sᵀ = S)
    (k : ℕ) (hk : 0 < k) {u : ℝ} (hu : 0 ≤ u) (x : ι → ℝ)
    (hx : u * rcLen x ^ 2 < rcLen (S *ᵥ x) ^ 2) :
    u ^ k < Matrix.trace (S ^ (2 * k)) := by
  obtain ⟨Q, d, hL, hR, he⟩ := rc_eigen S hs
  let y := Qᵀ *ᵥ x
  have hy : Q *ᵥ y = x := by
    unfold y
    rw [Matrix.mulVec_mulVec, hR, Matrix.one_mulVec]
  have hlarge : ∃ i, u < d i ^ 2 := by
    rw [← hy, Matrix.mulVec_mulVec y S Q, he, ← Matrix.mulVec_mulVec,
      rctw_len hL, rctw_len hL] at hx
    simp only [rc_len_sq, dotProduct, Matrix.mulVec_diagonal, Finset.mul_sum] at hx
    by_contra hn
    apply not_le_of_gt hx
    refine Finset.sum_le_sum fun i _ => ?_
    have hi : d i ^ 2 ≤ u := le_of_not_gt fun h => hn ⟨i, h⟩
    rw [mul_mul_mul_comm, ← sq (d i)]
    exact mul_le_mul_of_nonneg_right hi (mul_self_nonneg _)
  obtain ⟨i, hi⟩ := hlarge
  rw [rctw_trace hL hR he]
  exact (pow_lt_pow_left₀ hi hu hk.ne').trans_le
    (Finset.single_le_sum (f := fun j => (d j ^ 2) ^ k)
      (fun j _ => pow_nonneg (sq_nonneg (d j)) k) (Finset.mem_univ i))

theorem rcmst_lift {w : Ω → ℝ} (hw : ∀ B, 0 ≤ w B) {f g : Ω → ℝ} {x y : ℝ}
    (h : ∀ B, x * f B ≤ y * g B) : x * rcE w f ≤ y * rcE w g := by
  rw [rcE, rcE, mul_sum, mul_sum]
  apply sum_le_sum
  intro B _
  rw [mul_left_comm x, mul_left_comm y]
  exact mul_le_mul_of_nonneg_left (h B) (hw B)

theorem rcmst_bit {p c u v s t : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (hc : 0 ≤ c)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (h : 2 * (u - v) ≤ c * (s + t)) :
    2 * (p * ((1 - p) * u) + (1 - p) * ((0 - p) * v)) ≤ c * (p * s + (1 - p) * t) := by
  have hq := sub_nonneg.mpr hp1
  calc
    _ = p * (1 - p) * (2 * (u - v)) := by ring
    _ ≤ p * (1 - p) * (c * (s + t)) := mul_le_mul_of_nonneg_left h (mul_nonneg hp hq)
    _ = c * (p * (1 - p) * s + p * (1 - p) * t) := by ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ hc
      exact add_le_add (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hp
        (sub_le_self _ hp)) hs) (mul_le_mul_of_nonneg_right (mul_le_of_le_one_left hq hp1) ht)

theorem rcmst_update [DecidableEq κ] {p c : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (hc : 0 ≤ c)
    (i : κ) (f g : (κ → Bool) → ℝ) (hg : ∀ B, 0 ≤ g B)
    (h : ∀ B, 2 * (f (Function.update B i true) - f (Function.update B i false)) ≤
      c * (g (Function.update B i true) + g (Function.update B i false))) :
    2 * rcE (rcBer p) (fun B => (rcBit (B i) - p) * f B) ≤ c * rcE (rcBer p) g := by
  unfold rcBer
  have hw := rc_coin hp hp1
  rw [rc_update _ hw i (fun B => (rcBit (B i) - p) * f B), rc_update _ hw i g]
  apply rcmst_lift (rc_iid κ hw).1
  intro B
  simp only [rcE, Fintype.sum_bool, Function.update_self]
  exact rcmst_bit hp hp1 hc (hg _) (hg _) (h B)

omit [Fintype ι] in
theorem rcmst_sub [DecidableEq κ] (A : κ → Matrix ι ι ℝ) (p : ℝ) (B : κ → Bool) (i : κ) :
    rcSum A p (Function.update B i true) - rcSum A p (Function.update B i false) = A i := by
  rw [rcSum, rcSum, ← sum_sub_distrib, sum_eq_single i]
  · rw [Function.update_self, Function.update_self, ← sub_smul, sub_sub_sub_cancel_right]
    change ((1 : ℝ) - 0) • A i = A i
    rw [sub_zero, one_smul]
  · intro k _ hk
    rw [Function.update_of_ne hk, Function.update_of_ne hk, sub_self]
  · exact fun h => (h (mem_univ i)).elim

omit [Fintype ι] in
theorem rcmst_symm (A : κ → Matrix ι ι ℝ) (ha : ∀ i, (A i)ᵀ = A i) (p : ℝ) (B : κ → Bool) :
    (rcSum A p B)ᵀ = rcSum A p B := by
  simp only [rcSum, Matrix.transpose_sum, Matrix.transpose_smul, ha]

theorem rcmst_expand [DecidableEq ι] (A : κ → Matrix ι ι ℝ) (p : ℝ) (B : κ → Bool)
    (j : ℕ) : Matrix.trace (rcSum A p B ^ (2 * (j + 1))) =
      ∑ i, (rcBit (B i) - p) * Matrix.trace (A i * rcSum A p B ^ (2 * j + 1)) := by
  rw [show 2 * (j + 1) = 2 * j + 1 + 1 by ring, pow_succ']
  simp only [rcSum, Matrix.sum_mul, Matrix.smul_mul, Matrix.trace_sum, Matrix.trace_smul,
    smul_eq_mul]

theorem rcmst_group (w : Ω → ℝ) (f : κ → Ω → ℝ) (c : ℝ) :
    c * rcE w (fun B => ∑ i, f i B) = ∑ i, c * rcE w (f i) := by
  rw [← mul_sum]
  congr 1
  simp only [rcE, mul_sum]
  rw [sum_comm]

theorem rc_moment_step [DecidableEq ι] [DecidableEq κ] (A : κ → Matrix ι ι ℝ)
    (ha : ∀ i, (A i)ᵀ = A i) {a p : ℝ}
    (hb : ∀ x : ι → ℝ, ∑ i, rcLen (A i *ᵥ x) ^ 2 ≤ a * rcLen x ^ 2)
    (hp : 0 ≤ p) (hp1 : p ≤ 1) (j : ℕ) :
    2 * rcE (rcBer p) (fun B => Matrix.trace (rcSum A p B ^ (2 * (j + 1)))) ≤
      (2 * (j : ℝ) + 1) * a * rcE (rcBer p) (fun B => Matrix.trace (rcSum A p B ^ (2 * j))) := by
  let c := 2 * (j : ℝ) + 1
  let f (i : κ) (B : κ → Bool) := Matrix.trace (A i * rcSum A p B ^ (2 * j + 1))
  let g (i : κ) (B : κ → Bool) := Matrix.trace (A i ^ 2 * rcSum A p B ^ (2 * j))
  have hc : 0 ≤ c := by unfold c; positivity
  have hs := rcmst_symm A ha p
  have hsq (B : κ → Bool) := rc_trace_sq A (rcSum A p B) ha (hs B) hb j
  have hi (i : κ) : 2 * rcE (rcBer p) (fun B => (rcBit (B i) - p) * f i B) ≤
      c * rcE (rcBer p) (g i) := by
    apply rcmst_update hp hp1 hc i (f i) (g i) (fun B => (hsq B).1 i)
    intro B
    have h := rc_gap _ _ (hs (Function.update B i true)) (hs (Function.update B i false)) j
    rw [rcmst_sub, mul_sub, Matrix.trace_sub, mul_add, Matrix.trace_add] at h
    exact h
  calc
    _ = 2 * rcE (rcBer p) (fun B => ∑ i, (rcBit (B i) - p) * f i B) := by
      simp only [rcmst_expand, f]
    _ ≤ c * rcE (rcBer p) (fun B => ∑ i, g i B) := by
      rw [rcmst_group (rcBer p) (fun i B => (rcBit (B i) - p) * f i B), rcmst_group _ g]
      exact sum_le_sum fun i _ => hi i
    _ ≤ _ := by
      apply rcmst_lift (rc_ber κ hp hp1).1
      intro B
      rw [mul_assoc _ a]
      exact mul_le_mul_of_nonneg_left (hsq B).2 hc

theorem rcmo_iter (M : ℕ → ℝ) {a c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (h0 : M 0 = c)
    (hs : ∀ j : ℕ, 2 * M (j + 1) ≤ (2 * (j : ℝ) + 1) * a * M j)
    (k j : ℕ) (hj : j ≤ k) : M j ≤ c * ((k : ℝ) * a) ^ j := by
  induction j with
  | zero => rw [h0, pow_zero, mul_one]
  | succ j ih =>
    have hj' : (j : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hj
    have hfac : 2 * (j : ℝ) + 1 ≤ 2 * (k : ℝ) := by linarith only [hj']
    apply le_of_mul_le_mul_left _ (show (0 : ℝ) < 2 by positivity)
    calc
      _ ≤ (2 * (j : ℝ) + 1) * a * M j := hs j
      _ ≤ (2 * (j : ℝ) + 1) * a * (c * ((k : ℝ) * a) ^ j) :=
        mul_le_mul_of_nonneg_left (ih (Nat.le_of_succ_le hj)) (by positivity)
      _ ≤ 2 * (k : ℝ) * a * (c * ((k : ℝ) * a) ^ j) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hfac ha) (by positivity)
      _ = _ := by rw [pow_succ]; ring

theorem rcmo_markov {w : Ω → ℝ} (hw : RcLaw w) (E : Ω → Prop) (f : Ω → ℝ)
    (hf : ∀ B, 0 ≤ f B) {u : ℝ} (h : ∀ B, E B → u ≤ f B) :
    u * rcPr w E ≤ rcE w f := by
  unfold rcPr
  rw [← one_mul (rcE w f)]
  apply rcmst_lift hw.1
  intro B
  rw [one_mul]
  by_cases he : E B
  · rw [ite_eq_left he, mul_one]
    exact h B he
  · rw [ite_eq_right he, mul_zero]
    exact hf B

theorem rc_moment [DecidableEq ι] (A : κ → Matrix ι ι ℝ)
    (ha : ∀ i, (A i)ᵀ = A i) {a p : ℝ}
    (hb : ∀ x : ι → ℝ, ∑ i, rcLen (A i *ᵥ x) ^ 2 ≤ a * rcLen x ^ 2)
    (apos : 0 < a) (hp : 0 ≤ p) (hp1 : p ≤ 1) (k : ℕ) (hk : 0 < k) :
    (9 : ℝ) ^ k * rcPr (rcBer p) (fun B => ∃ x,
      9 * (k : ℝ) * a * rcLen x ^ 2 < rcLen (rcSum A p B *ᵥ x) ^ 2) ≤ Fintype.card ι := by
  classical
  let T (j : ℕ) (B : κ → Bool) := Matrix.trace (rcSum A p B ^ (2 * j))
  let M (j : ℕ) := rcE (rcBer p) (T j)
  let E (B : κ → Bool) := ∃ x, 9 * (k : ℝ) * a * rcLen x ^ 2 < rcLen (rcSum A p B *ᵥ x) ^ 2
  have hw := rc_ber κ hp hp1
  have hs := rcmst_symm A ha p
  have h0 : M 0 = (Fintype.card ι : ℝ) := by
    simp only [M, T, mul_zero, pow_zero, Matrix.trace_one, rcE, ← sum_mul, hw.2, one_mul]
  have hstep : ∀ j : ℕ, 2 * M (j + 1) ≤ (2 * (j : ℝ) + 1) * a * M j :=
    rc_moment_step A ha hb hp hp1
  have htail : (9 * (k : ℝ) * a) ^ k * rcPr (rcBer p) E ≤ M k := by
    apply rcmo_markov hw E (T k) (fun B => rc_trace_nonneg _ (hs B) k)
    intro B hB
    obtain ⟨x, hx⟩ := hB
    exact (rc_trace_witness _ (hs B) k hk (u := 9 * (k : ℝ) * a) (by positivity) x hx).le
  apply le_of_mul_le_mul_right _ (show 0 < ((k : ℝ) * a) ^ k by positivity)
  calc
    (9 : ℝ) ^ k * rcPr (rcBer p) E * ((k : ℝ) * a) ^ k =
        (9 * (k : ℝ) * a) ^ k * rcPr (rcBer p) E := by
      rw [mul_assoc (9 : ℝ) (k : ℝ) a, mul_pow (9 : ℝ), mul_right_comm]
    _ ≤ M k := htail
    _ ≤ _ := rcmo_iter M apos.le (by positivity) h0 hstep k k le_rfl

omit [Fintype ι] in
theorem rc_atom_sym (P : Matrix ι ι ℝ) (i : ι) :
    (rcAtom P i)ᵀ = rcAtom P i := by
  ext j k
  exact mul_comm (P i k) (P i j)

theorem rca_mulVec (P : Matrix ι ι ℝ) (i : ι) (x : ι → ℝ) :
    rcAtom P i *ᵥ x = (P *ᵥ x) i • P i := by
  funext j
  change (∑ k, P i j * P i k * x k) = (P i ⬝ᵥ x) * P i j
  rw [mul_comm (P i ⬝ᵥ x), dotProduct, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => mul_assoc (P i j) (P i k) (x k)

theorem rc_atom_bound {P : Matrix ι ι ℝ} {a : ℝ} (h : RcProj P a) (ha : 0 ≤ a)
    (x : ι → ℝ) :
    ∑ i, rcLen (rcAtom P i *ᵥ x) ^ 2 ≤ a * rcLen x ^ 2 := by
  calc
    _ ≤ a * rcLen (P *ᵥ x) ^ 2 := by
      rw [rc_len_sq (P *ᵥ x), dotProduct, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i _
      rw [rca_mulVec, rc_len_smul, mul_pow, sq_abs, mul_comm (_ ^ 2), ← sq]
      exact mul_le_mul_of_nonneg_right (rc_p_row h i) (sq_nonneg _)
    _ ≤ _ := mul_le_mul_of_nonneg_left
      ((sq_le_sq₀ (rc_len_nn _) (rc_len_nn _)).mpr (rc_p_len h x)) ha

theorem rca_dot (P : Matrix ι ι ℝ) (i : ι) (x : ι → ℝ) :
    x ⬝ᵥ (rcAtom P i *ᵥ x) = (P *ᵥ x) i * (P *ᵥ x) i := by
  rw [rca_mulVec, dotProduct_smul, smul_eq_mul, dotProduct_comm x (P i)]
  rfl

theorem rc_atom_dot (P : Matrix ι ι ℝ) (p : ℝ) (B : ι → Bool) (x : ι → ℝ) :
    x ⬝ᵥ (rcSum (rcAtom P) p B *ᵥ x) =
      rcLen (rcMask B (P *ᵥ x)) ^ 2 - p * rcLen (P *ᵥ x) ^ 2 := by
  rw [rcSum, Matrix.sum_mulVec, dotProduct_sum, rc_len_sq, rc_len_sq]
  simp only [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, rca_dot]
  unfold dotProduct
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  cases h : B i <;> simp [rcBit, rcMask, h, sub_mul]


theorem rcang_exp {q n t : ℝ} {k : ℕ} (hq : 0 ≤ q) (ht : 20 * t ≤ (k : ℝ))
    (h : (9 : ℝ) ^ k * q ≤ n) : q ≤ n * (2 * Real.exp (-(20 * t))) := by
  have he : Real.exp (20 * t) ≤ (9 : ℝ) ^ k := by
    calc
      _ ≤ Real.exp (k : ℝ) := Real.exp_le_exp.mpr ht
      _ = Real.exp 1 ^ k := by rw [← Real.exp_nat_mul, mul_one]
      _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le (by linarith only [Real.exp_one_lt_three]) k
  have hq' : q ≤ n * Real.exp (-(20 * t)) := by
    rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀' (Real.exp_pos _)]
    exact (mul_le_mul_of_nonneg_right he hq).trans h
  linarith only [hq, hq']

theorem rcang_good {P : Matrix ι ι ℝ} {p a : ℝ} (h : RcProj P a) (ha : 0 < a)
    (hp : 0 ≤ p) (k : ℕ) (hb : p + 3 * Real.sqrt ((k : ℝ) * a) ≤ (1 / 32 : ℝ) ^ 2)
    (B : ι → Bool) (hg : ∀ x, rcLen (rcSum (rcAtom P) p B *ᵥ x) ^ 2 ≤
      9 * (k : ℝ) * a * rcLen x ^ 2) : RcAngle P B := by
  intro x
  have hx := rc_len_nn x
  have hl : rcLen (rcSum (rcAtom P) p B *ᵥ x) ≤ 3 * Real.sqrt ((k : ℝ) * a) * rcLen x := by
    apply (sq_le_sq₀ (rc_len_nn _) (show 0 ≤ 3 * Real.sqrt ((k : ℝ) * a) * rcLen x by positivity)).mp
    calc
      _ ≤ 9 * (k : ℝ) * a * rcLen x ^ 2 := hg x
      _ = _ := by
        rw [mul_pow (3 * Real.sqrt _), mul_pow (3 : ℝ),
          Real.sq_sqrt (show 0 ≤ (k : ℝ) * a by positivity)]
        ring
  have hd := ((le_abs_self _).trans (rc_cs x _)).trans (mul_le_mul_of_nonneg_left hl hx)
  rw [rc_atom_dot] at hd
  have hproj := mul_le_mul_of_nonneg_left ((sq_le_sq₀ (rc_len_nn _) hx).mpr (rc_p_len h x)) hp
  apply (sq_le_sq₀ (rc_len_nn _) (show 0 ≤ rcLen x / 32 by positivity)).mp
  linarith only [hd, hproj, mul_le_mul_of_nonneg_right hb (sq_nonneg (rcLen x))]

theorem rc_angle {P : Matrix ι ι ℝ} {p a t : ℝ} (h : RcProj P a) (ha : 0 < a)
    (hp : 0 ≤ p) (hp1 : p ≤ 1) (k : ℕ) (hk : 0 < k) (hk1 : 20 * t ≤ (k : ℝ))
    (hb : p + 3 * Real.sqrt ((k : ℝ) * a) ≤ (1 / 32 : ℝ) ^ 2) :
    rcPr (rcBer p) (fun B => ¬ RcAngle P B) ≤ rcErrV ι t := by
  classical
  have hw := rc_ber ι hp hp1
  unfold rcErrV
  apply rcang_exp (rc_prob_nn hw _) hk1
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    (rc_moment (rcAtom P) (rc_atom_sym P) (rc_atom_bound h ha.le) ha hp hp1 k hk)
  apply rc_prob_mono hw
  intro B hn
  by_contra hbad
  exact hn (rcang_good h ha hp k hb B (fun x => le_of_not_gt fun hx => hbad ⟨x, hx⟩))


theorem rc_mgf_flip (t : ℝ) :
    rcE (rcCoin (1/2)) (fun z => Real.exp (t * rcSign z)) ≤ Real.exp (t^2/2) := by
  refine le_trans (le_of_eq ?_) (Real.cosh_le_exp_half_sq t)
  simp [rcE, rcCoin, rcSign, Real.cosh_eq]
  ring

theorem rcmg_cosh_sub (s : ℝ) (hs : 0 ≤ s) :
    Real.cosh s - 1 ≤ Real.exp s * s^2 / 2 := by
  have ha : 0 ≤ 1 - Real.exp (-s) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hs))
  have hb : 1 - Real.exp (-s) ≤ s := by linarith [Real.add_one_le_exp (-s)]
  have hcancel : Real.exp s * Real.exp (-s) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  calc
    Real.cosh s - 1 = (Real.exp s - 2 * (Real.exp s * Real.exp (-s)) +
        (Real.exp s * Real.exp (-s)) * Real.exp (-s)) / 2 := by
      rw [hcancel, Real.cosh_eq]
      ring
    _ = Real.exp s * (1 - Real.exp (-s))^2 / 2 := by ring
    _ ≤ _ := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha hb 2) (Real.exp_pos s).le) (by norm_num)

theorem rcmg_sparse_aux {h s : ℝ} (hh : 0 < h) (hs : 0 ≤ s) :
    Real.exp (-h) * Real.cosh s + (1 - Real.exp (-h)) ≤ Real.exp (2*s^2/h) := by
  rcases le_total s (h/2) with hsmall | hlarge
  · have hc : Real.exp (-h) * Real.exp s ≤ 2 / h := by
      rw [← Real.exp_add, show -h + s = -(h - s) by ring, Real.exp_neg,
        inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos _) hh]
      linarith [Real.add_one_le_exp (h - s)]
    calc
      _ = Real.exp (-h) * (Real.cosh s - 1) + 1 := by ring
      _ ≤ Real.exp (-h) * (Real.exp s * s^2 / 2) + 1 :=
        add_le_add_left (mul_le_mul_of_nonneg_left (rcmg_cosh_sub s hs)
          (Real.exp_pos _).le) _
      _ = (Real.exp (-h) * Real.exp s) * (s^2 / 2) + 1 := by ring
      _ ≤ (2 / h) * (s^2 / 2) + 1 :=
        add_le_add_left (mul_le_mul_of_nonneg_right hc (by positivity)) _
      _ = s^2/h + 1 := by ring
      _ ≤ Real.exp (s^2/h) := Real.add_one_le_exp _
      _ ≤ _ := Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by nlinarith) hh.le)
  · have hc : Real.cosh s ≤ Real.exp s := by
      rw [Real.cosh_eq]
      linarith [Real.exp_le_exp.mpr (show -s ≤ s by linarith)]
    have hp : 0 ≤ 1 - Real.exp (-h) :=
      sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
    calc
      _ ≤ Real.exp (-h) * Real.exp s + (1 - Real.exp (-h)) * Real.exp s :=
        add_le_add (mul_le_mul_of_nonneg_left hc (Real.exp_pos _).le)
          (le_mul_of_one_le_right hp (Real.one_le_exp_iff.mpr hs))
      _ = Real.exp s := by ring
      _ ≤ _ := Real.exp_le_exp.mpr ((le_div_iff₀ hh).mpr (by nlinarith))

theorem rc_mgf_sparse {h : ℝ} (hh : 16 ≤ h) (t : ℝ) :
    rcE (rcCoin (Real.exp (-h))) (fun b => rcE (rcCoin (1/2))
      (fun z => Real.exp (t * (rcBit b * rcSign z)))) ≤ Real.exp (2*t^2/h) := by
  have hm := rcmg_sparse_aux (show 0 < h by linarith) (abs_nonneg t)
  rw [Real.cosh_abs, sq_abs] at hm
  refine le_trans (le_of_eq ?_) hm
  simp [rcE, rcCoin, rcBit, rcSign, Real.cosh_eq]
  ring

theorem rcmg_chord (t x : ℝ) (hl : -1 ≤ x) (hu : x ≤ 1) :
    Real.exp (t * x) ≤ (1 + x) / 2 * Real.exp t + (1 - x) / 2 * Real.exp (-t) := by
  have hc := convexOn_exp.2 (Set.mem_univ t) (Set.mem_univ (-t))
    (show 0 ≤ (1 + x) / 2 by linarith) (show 0 ≤ (1 - x) / 2 by linarith) (by ring)
  simp only [smul_eq_mul] at hc
  rw [show (1 + x) / 2 * t + (1 - x) / 2 * -t = t * x by ring] at hc
  exact hc

theorem rc_mgf_center {q : ℝ} (hq : 0 ≤ q) (hq1 : q ≤ 1) (t : ℝ) :
    rcE (rcCoin q) (fun z => Real.exp (t * (rcBit z - q))) ≤ Real.exp (t^2/2) := by
  rw [rcE, Fintype.sum_bool]
  change q * Real.exp (t * (1 - q)) + (1 - q) * Real.exp (t * (0 - q)) ≤ _
  refine le_trans (add_le_add
    (mul_le_mul_of_nonneg_left (rcmg_chord t (1 - q) (by linarith) (by linarith)) hq)
    (mul_le_mul_of_nonneg_left (rcmg_chord t (0 - q) (by linarith) (by linarith))
      (sub_nonneg.mpr hq1))) ?_
  refine le_trans (le_of_eq ?_) (Real.cosh_le_exp_half_sq t)
  rw [Real.cosh_eq]
  ring


theorem rcti_sum_mgf {w : Ω → ℝ} (hw : RcLaw w) (f : Ω → ℝ) {b : ℝ}
    (mg : ∀ t : ℝ, rcE w (fun z => Real.exp (t * f z)) ≤ Real.exp (b * t^2))
    (c : ι → ℝ) (t : ℝ) :
    rcE (rcIID w) (fun s : ι → Ω => Real.exp (t * (c ⬝ᵥ (fun i => f (s i))))) ≤
      Real.exp (b * t^2 * rcLen c ^ 2) := by
  calc
    _ = ∏ i, rcE w (fun z => Real.exp (t * c i * f z)) := by
      rw [← rc_factor w (fun i z => Real.exp (t * c i * f z))]
      simp only [dotProduct, mul_sum, Real.exp_sum, mul_assoc]
    _ ≤ ∏ i, Real.exp (b * (t * c i)^2) := by
      refine prod_le_prod₀ ?_ (fun i _ => mg (t * c i))
      exact fun i _ => sum_nonneg fun z _ => mul_nonneg (hw.1 z) (Real.exp_pos _).le
    _ = _ := by
      rw [← Real.exp_sum, rc_len_sq, dotProduct, mul_sum]
      exact congrArg Real.exp (sum_congr rfl fun i _ => by ring)

theorem rcti_markov {w : Ω → ℝ} (hw : RcLaw w) (g : Ω → ℝ) {t u a : ℝ} (ht : 0 ≤ t)
    (hm : rcE w (fun z => Real.exp (t * g z)) ≤ Real.exp a) :
    rcPr w (fun z => u < g z) ≤ Real.exp (a - t*u) := by
  rw [Real.exp_sub, le_div_iff₀ (Real.exp_pos _), rcp_pr, sum_mul]
  refine le_trans ?_ hm
  apply sum_le_sum
  intro z _
  by_cases hz : u < g z
  · rw [ite_eq_left hz]
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hz.le ht)) (hw.1 z)
  · rw [ite_eq_right hz, zero_mul]
    exact mul_nonneg (hw.1 z) (Real.exp_pos _).le

theorem rc_tail {w : Ω → ℝ} (hw : RcLaw w) (f : Ω → ℝ) {b : ℝ}
    (mg : ∀ t : ℝ, rcE w (fun z => Real.exp (t * f z)) ≤ Real.exp (b * t^2))
    (c : ι → ℝ) {u t : ℝ} (ht : 0 ≤ t) :
    rcPr (rcIID w) (fun s : ι → Ω => u < |c ⬝ᵥ (fun i => f (s i))|) ≤
      2 * Real.exp (b * t^2 * rcLen c ^ 2 - t*u) := by
  let g : (ι → Ω) → ℝ := fun s => c ⬝ᵥ (fun i => f (s i))
  have hi := rc_iid ι hw
  have hneg : rcE (rcIID w) (fun s => Real.exp (t * -g s)) ≤
      Real.exp (b * t^2 * rcLen c ^ 2) := by
    simpa only [g, neg_mul, mul_neg, neg_sq] using rcti_sum_mgf hw f mg c (-t)
  rw [two_mul]
  refine le_trans (rc_prob_mono hi ?_) (le_trans
    (rc_prob_or hi (fun s => u < g s) (fun s => u < -g s)) (add_le_add
      (rcti_markov hi g ht (rcti_sum_mgf hw f mg c t))
      (rcti_markov hi (fun s => -g s) ht hneg)))
  exact fun _ hs => lt_abs.mp hs

theorem rc_tail_sq {w : Ω → ℝ} (hw : RcLaw w) (f : Ω → ℝ) {b : ℝ}
    (mg : ∀ t : ℝ, rcE w (fun z => Real.exp (t * f z)) ≤ Real.exp (b * t^2))
    (c : ι → ℝ) {u R : ℝ} (hu : 0 ≤ u) (hR : 0 < R) (hb : b * rcLen c ^ 2 ≤ R) :
    rcPr (rcIID w) (fun s : ι → Ω => u < |c ⬝ᵥ (fun i => f (s i))|) ≤
      2 * Real.exp (-(u^2)/(4*R)) := by
  let t := u / (2 * R)
  refine le_trans (rc_tail hw f mg c (show 0 ≤ t by unfold t; positivity)) ?_
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Real.exp_le_exp.mpr
  calc
    _ = b * rcLen c ^ 2 * t^2 - t*u := by ring
    _ ≤ R * t^2 - t*u := sub_le_sub (mul_le_mul_of_nonneg_right hb (sq_nonneg t)) le_rfl
    _ = -(u^2)/(4*R) := by
      unfold t
      field_simp
      ring

theorem rcbn_coin {q t : ℝ} (hq : 0 ≤ q) (ht : |t| ≤ 1) :
    rcE (rcCoin q) (fun z => Real.exp (t * (rcBit z - q))) ≤ Real.exp (2*q*t^2) := by
  have he : Real.exp t - 1 - t ≤ 2*t^2 := by
    refine (le_abs_self _).trans ((Real.abs_exp_sub_one_sub_id_le ht).trans ?_)
    nlinarith
  rw [rcE, Fintype.sum_bool]
  change q * Real.exp (t * (1 - q)) + (1 - q) * Real.exp (t * (0 - q)) ≤ _
  calc
    _ = Real.exp (-q*t) * (q * (Real.exp t - 1) + 1) := by
      rw [show t * (1 - q) = -q*t + t by ring, Real.exp_add,
        show t * (0 - q) = -q*t by ring]
      ring
    _ ≤ Real.exp (-q*t) * Real.exp (q * (Real.exp t - 1)) :=
      mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (Real.exp_pos _).le
    _ = Real.exp (q * (Real.exp t - 1 - t)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    _ ≤ _ := Real.exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_left he hq])

theorem rcbn_sum {q a t : ℝ} (hq : 0 < q) (hq1 : q ≤ 1) (c : ι → ℝ)
    (hm : RcSmall c a) (hv : rcLen c ^ 2 ≤ a) (ht : |t| * a ≤ 1) :
    rcE (rcBer q) (fun B : ι → Bool =>
      Real.exp (t * (c ⬝ᵥ (fun i => rcBit (B i) - q)))) ≤ Real.exp (2*q*t^2*a) := by
  have hw := rc_coin hq.le hq1
  have hc : ∀ i, |t * c i| ≤ 1 := by
    intro i
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left (hm i) (abs_nonneg t)).trans ht
  calc
    _ = ∏ i, rcE (rcCoin q) (fun z => Real.exp (t * c i * (rcBit z - q))) := by
      rw [← rc_factor (rcCoin q) (fun i z => Real.exp (t * c i * (rcBit z - q)))]
      simp only [dotProduct, mul_sum, Real.exp_sum, mul_assoc]
      rfl
    _ ≤ ∏ i, Real.exp (2*q*(t*c i)^2) := by
      refine prod_le_prod₀ ?_ (fun i _ => rcbn_coin hq.le (hc i))
      exact fun i _ => sum_nonneg fun z _ => mul_nonneg (hw.1 z) (Real.exp_pos _).le
    _ = Real.exp (2*q*t^2 * rcLen c ^ 2) := by
      rw [← Real.exp_sum, rc_len_sq, dotProduct, mul_sum]
      exact congrArg Real.exp (sum_congr rfl fun i _ => by ring)
    _ ≤ _ := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hv (by positivity))

theorem rc_bernst {q a : ℝ} (hq : 0 < q) (hq1 : q ≤ 1) (ha : 0 < a)
    (c : ι → ℝ) (hm : RcSmall c a) (hv : rcLen c ^ 2 ≤ a) :
    rcPr (rcBer q) (fun B : ι → Bool => q/4 < |c ⬝ᵥ (fun i => rcBit (B i) - q)|) ≤
      2 * Real.exp (-q/(128*a)) := by
  let g : (ι → Bool) → ℝ := fun B => c ⬝ᵥ (fun i => rcBit (B i) - q)
  let t := 1 / (16*a)
  have ht : 0 ≤ t := by unfold t; positivity
  have ht1 : |t| * a ≤ 1 := by
    rw [abs_of_nonneg ht]
    unfold t
    field_simp
    linarith
  have hp := rcbn_sum hq hq1 c hm hv ht1
  have hn : rcE (rcBer q) (fun B => Real.exp (t * -g B)) ≤ Real.exp (2*q*t^2*a) := by
    simpa only [g, neg_mul, mul_neg, neg_sq] using
      rcbn_sum hq hq1 c hm hv (t := -t) (by rw [abs_neg]; exact ht1)
  have hw := rc_ber ι hq.le hq1
  have he : -q/(128*a) = 2*q*t^2*a - t*(q/4) := by
    unfold t
    field_simp
    ring
  rw [he, two_mul]
  refine le_trans (rc_prob_mono hw ?_) (le_trans
    (rc_prob_or hw (fun B => q/4 < g B) (fun B => q/4 < -g B))
    (add_le_add (rcti_markov hw g ht hp) (rcti_markov hw (fun B => -g B) ht hn)))
  exact fun _ hs => lt_abs.mp hs

theorem rcdt_step {q b : ℝ} (hq : 0 < q) (hb : 0 < b)
    (r X : ι → ℝ) (A : ι → Bool) :
    r ⬝ᵥ rcStep q A X =
      b/q * ((fun j => r j * X j / b) ⬝ᵥ (fun j => rcBit (A j) - q)) := by
  rw [dotProduct, dotProduct, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  cases h : A j <;> simp [rcStep, rcMask, rcBit, h] <;> field_simp

theorem rcdt_one {P : Matrix ι ι ℝ} {X : ι → ℝ} {a q b : ℝ}
    (hp : RcProj P a) (ha : 0 < a) (hq : 0 < q) (hq1 : q ≤ 1)
    (hb : 0 < b) (hx : RcSmall X b) (i : ι) :
    rcPr (rcBer q) (fun A : ι → Bool => b/4 < |(-(P *ᵥ rcStep q A X)) i|) ≤
      2 * Real.exp (-q/(128*a)) := by
  let c : ι → ℝ := fun j => P i j * X j / b
  have hc (j : ι) : |c j| ≤ |P i j| := by
    unfold c
    rw [abs_div, abs_mul, abs_of_pos hb, div_le_iff₀ hb]
    exact mul_le_mul_of_nonneg_left (hx j) (abs_nonneg _)
  have hm : RcSmall c a := fun j => (hc j).trans (rc_p_ent hp i j)
  have hv : rcLen c ^ 2 ≤ a := by
    refine le_trans ?_ (rc_p_row hp i)
    rw [rc_len_sq, rc_len_sq, dotProduct, dotProduct]
    apply Finset.sum_le_sum
    intro j _
    simpa only [sq] using sq_le_sq.mpr (hc j)
  refine le_trans (rc_prob_mono (rc_ber ι hq.le hq1) ?_) (rc_bernst hq hq1 ha c hm hv)
  intro A h
  rw [Pi.neg_apply, abs_neg, Matrix.mulVec_apply, rcdt_step hq hb, abs_mul,
    abs_of_pos (div_pos hb hq)] at h
  apply lt_of_mul_lt_mul_left _ (div_pos hb hq).le
  calc
    b/q * (q/4) = b/4 := by field_simp
    _ < _ := h

theorem rc_detect {P : Matrix ι ι ℝ} {X : ι → ℝ} {a q b t : ℝ}
    (hp : RcProj P a) (ha : 0 < a) (hq : 0 < q) (hq1 : q ≤ 1)
    (hb : 0 < b) (hqbig : 20*t ≤ q/(128*a)) (hx : RcSmall X b) :
    rcPr (rcBer q) (fun A : ι → Bool => ¬ RcSmall (-(P *ᵥ rcStep q A X)) (b/4)) ≤
      rcErrV ι t := by
  let F := fun (i : ι) (A : ι → Bool) => b/4 < |(-(P *ᵥ rcStep q A X)) i|
  have hw := rc_ber ι hq.le hq1
  refine le_trans (rc_prob_mono hw ?_) (le_trans (rc_prob_exists hw F) ?_)
  · intro A h
    obtain ⟨i, hi⟩ := not_forall.mp h
    exact ⟨i, lt_of_not_ge hi⟩
  · calc
      _ ≤ ∑ _i : ι, 2 * Real.exp (-(20*t)) := by
        apply Finset.sum_le_sum
        intro i _
        refine (rcdt_one hp ha hq hq1 hb hx i).trans ?_
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        apply Real.exp_le_exp.mpr
        rw [neg_div]
        exact neg_le_neg hqbig
      _ = rcErrV ι t := by rw [sum_const, card_univ, nsmul_eq_mul, rcErrV]


-- The empty packing also covers the case of a zero-dimensional space.
theorem rcn_sphere (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] :
    ∃ S : Finset E, S.card ≤ 5 ^ Module.finrank ℝ E ∧
      (∀ y ∈ S, ‖y‖ = 2) ∧ ∀ x : E, ‖x‖ = 2 → ∃ y ∈ S, ‖x - y‖ < 1 := by
  let sizes : Set ℕ := {n | ∃ S : Finset E, S.card = n ∧
    (∀ y ∈ S, ‖y‖ = 2) ∧ ∀ y ∈ S, ∀ z ∈ S, y ≠ z → 1 ≤ ‖y - z‖}
  have hne : sizes.Nonempty := ⟨0, ∅, by simp⟩
  have hb : BddAbove sizes := by
    refine ⟨5 ^ Module.finrank ℝ E, ?_⟩
    rintro _ ⟨S, rfl, hs, hd⟩
    exact Besicovitch.card_le_of_separated S (fun y hy => (hs y hy).le) hd
  obtain ⟨S, hcard, hs, hd⟩ := Nat.sSup_mem hne hb
  refine ⟨S, Besicovitch.card_le_of_separated S (fun y hy => (hs y hy).le) hd, hs, ?_⟩
  intro x hx
  by_contra! h
  have hxs : x ∉ S := by
    intro hmem
    have hzero := h x hmem
    rw [sub_self, norm_zero] at hzero
    exact (not_le_of_gt zero_lt_one) hzero
  have hi : (insert x S).card ∈ sizes := by
    refine ⟨insert x S, rfl, ?_, ?_⟩
    · intro y hy
      rcases Finset.mem_insert.mp hy with rfl | hy
      · exact hx
      · exact hs y hy
    · intro y hy z hz hyz
      rcases Finset.mem_insert.mp hy with rfl | hyS <;>
        rcases Finset.mem_insert.mp hz with rfl | hzS
      · exact (hyz rfl).elim
      · exact h z hzS
      · rw [norm_sub_rev]
        exact h y hyS
      · exact hd y hyS z hzS hyz
  have hmax := le_csSup hb hi
  rw [Finset.card_insert_of_notMem hxs, hcard] at hmax
  exact Nat.not_succ_le_self _ hmax

theorem rcn_len (x : EuclideanSpace ℝ ι) : rcLen x.ofLp = ‖x‖ := by
  change Real.sqrt (∑ i, x i * x i) = ‖x‖
  rw [← Real.sqrt_sq (norm_nonneg x), EuclideanSpace.real_norm_sq_eq]
  simp only [pow_two]

theorem rc_net (ι : Type) [Fintype ι] :
    ∃ T : Finset (ι → ℝ), T.card ≤ 5 ^ Fintype.card ι ∧
      (∀ x ∈ T, rcLen x ≤ 1) ∧
      ∀ x : ι → ℝ, rcLen x = 1 → ∃ y ∈ T, rcLen (x - y) ≤ 1/2 := by
  obtain ⟨S, hcard, hs, hcov⟩ := rcn_sphere (EuclideanSpace ℝ ι)
  let f := fun y : EuclideanSpace ℝ ι => ((1 / 2 : ℝ) • y).ofLp
  refine ⟨S.image f, Finset.card_image_le.trans ?_, ?_, ?_⟩
  · simpa only [finrank_euclideanSpace] using hcard
  · intro z hz
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
    dsimp only [f]
    rw [rcn_len, norm_smul, hs y hy]
    norm_num
  · intro x hx
    let u : EuclideanSpace ℝ ι := WithLp.toLp 2 x
    have hu : ‖u‖ = 1 := (rcn_len u).symm.trans hx
    obtain ⟨y, hy, hxy⟩ := hcov ((2 : ℝ) • u) (by rw [norm_smul, hu]; norm_num)
    refine ⟨f y, Finset.mem_image_of_mem f hy, ?_⟩
    have he : u - (1 / 2 : ℝ) • y = (1 / 2 : ℝ) • ((2 : ℝ) • u - y) := by
      rw [smul_sub, smul_smul]
      norm_num
    change rcLen (u - (1 / 2 : ℝ) • y).ofLp ≤ 1/2
    rw [rcn_len, he, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    linarith

-- Test a single functional at the net point nearest to its maximizing direction.
theorem rcns_bound {c : ℝ} (hc : 0 ≤ c) (T : Finset (ι → ℝ))
    (ht : ∀ x : ι → ℝ, rcLen x = 1 → ∃ y ∈ T, rcLen (x - y) ≤ 1/2)
    (z : ι → ℝ) (h : ∀ y ∈ T, |y ⬝ᵥ z| ≤ c) (x : ι → ℝ) :
    |x ⬝ᵥ z| ≤ 2 * c * rcLen x := by
  have hbound : rcLen z ≤ 2 * c := by
    by_cases hz : rcLen z = 0
    · rw [hz]
      exact mul_nonneg zero_le_two hc
    let u := (rcLen z)⁻¹ • z
    have hu : rcLen u = 1 := by
      rw [rc_len_smul, abs_of_nonneg (inv_nonneg.mpr (rc_len_nn z)), inv_mul_cancel₀ hz]
    have huZ : u ⬝ᵥ z = rcLen z := by
      rw [smul_dotProduct, smul_eq_mul, ← rc_len_sq, sq, ← mul_assoc, inv_mul_cancel₀ hz, one_mul]
    obtain ⟨y, hy, hd⟩ := ht u hu
    have hl := (le_abs_self _).trans ((rc_cs (u - y) z).trans
      (mul_le_mul_of_nonneg_right hd (rc_len_nn z)))
    rw [sub_dotProduct, huZ] at hl
    linarith only [hl, (le_abs_self _).trans (h y hy)]
  rw [mul_comm (2 * c)]
  exact (rc_cs x z).trans (mul_le_mul_of_nonneg_left hbound (rc_len_nn x))

theorem rcns_left (x : ι → ℝ) (y : κ → ℝ) (X : ι × κ → ℝ) :
    rcTens x y ⬝ᵥ X = x ⬝ᵥ (fun i => ∑ j, y j * X (i, j)) := by
  simp only [dotProduct, rcTens, Fintype.sum_prod_type, Finset.mul_sum, mul_assoc]

theorem rcns_right (x : ι → ℝ) (y : κ → ℝ) (X : ι × κ → ℝ) :
    rcTens x y ⬝ᵥ X = y ⬝ᵥ (fun j => ∑ i, x i * X (i, j)) := by
  simp only [dotProduct, rcTens, Fintype.sum_prod_type, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => mul_left_comm _ _ _

theorem rc_spec_net {X : ι × κ → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (T : Finset (ι → ℝ)) (S : Finset (κ → ℝ))
    (ht : ∀ x : ι → ℝ, rcLen x = 1 → ∃ y ∈ T, rcLen (x - y) ≤ 1/2)
    (hs : ∀ x : κ → ℝ, rcLen x = 1 → ∃ y ∈ S, rcLen (x - y) ≤ 1/2)
    (h : ∀ x ∈ T, ∀ y ∈ S, |rcTens x y ⬝ᵥ X| ≤ c) : RcSpec X (4*c) := by
  intro x y
  rw [rcns_left, show 4*c * rcLen x * rcLen y = 2 * (2*c * rcLen y) * rcLen x by ring]
  apply rcns_bound (mul_nonneg (mul_nonneg zero_le_two hc) (rc_len_nn y)) T ht
  intro u hu
  rw [← rcns_left, rcns_right]
  apply rcns_bound hc S hs
  intro v hv
  rw [← rcns_right]
  exact h u hu v hv

theorem rc_spec_prob {w : Ω → ℝ} (hw : RcLaw w) (X : Ω → ι × κ → ℝ)
    {c e : ℝ} (hc : 0 ≤ c) (he : 0 ≤ e)
    (h : ∀ (x : ι → ℝ) (y : κ → ℝ), rcLen x ≤ 1 → rcLen y ≤ 1 →
      rcPr w (fun s => c < |rcTens x y ⬝ᵥ X s|) ≤ e) :
    rcPr w (fun s => ¬ RcSpec (X s) (4*c)) ≤ 5 ^ Fintype.card ι * 5 ^ Fintype.card κ * e := by
  obtain ⟨T, hT, ht, htc⟩ := rc_net ι
  obtain ⟨S, hS, hs, hsc⟩ := rc_net κ
  let A := fun (p : ↥T × ↥S) (s : Ω) => c < |rcTens p.1.val p.2.val ⬝ᵥ X s|
  refine (rc_prob_mono hw (B := fun s => ∃ p, A p s) ?_).trans ((rc_prob_exists hw A).trans ?_)
  · intro s hbad
    by_contra hn
    apply hbad
    apply rc_spec_net hc T S htc hsc
    intro x hx y hy
    exact le_of_not_gt (fun hxy => hn ⟨(⟨x, hx⟩, ⟨y, hy⟩), hxy⟩)
  · calc
      _ ≤ ∑ _p : ↥T × ↥S, e :=
        sum_le_sum fun p _ => h _ _ (ht _ p.1.property) (hs _ p.2.property)
      _ = (T.card : ℝ) * S.card * e := by
        rw [sum_const, card_univ, Fintype.card_prod, Fintype.card_coe,
          Fintype.card_coe, nsmul_eq_mul, Nat.cast_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul (by exact_mod_cast hT) (by exact_mod_cast hS) (by positivity) (by positivity)) he

theorem rcgs_coeff {v X : ι → ℝ} {b q : ℝ} (hq : 0 < q)
    (hv : rcLen v ≤ 1) (hx : RcSmall X b) :
    rcLen (fun i => v i * X i / q) ^ 2 ≤ (b/q)^2 := by
  rw [rc_len_sq, dotProduct]
  calc
    _ ≤ ∑ i, v i * v i * (b/q)^2 := by
      refine sum_le_sum fun i _ => ?_
      rw [show v i * X i / q * (v i * X i / q) = v i * v i * (|X i|/q)^2 by
        rw [div_pow, sq_abs]
        ring]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right (hx i) hq.le) 2)
        (mul_self_nonneg _)
    _ = rcLen v ^ 2 * (b/q)^2 := by rw [rc_len_sq, dotProduct, sum_mul]
    _ ≤ _ := mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (rc_len_nn v) hv)

theorem rcgs_step {q : ℝ} (hq : 0 < q) (A : ι → Bool) (v X : ι → ℝ) :
    v ⬝ᵥ rcStep q A X = (fun i => v i * X i / q) ⬝ᵥ (fun i => rcBit (A i) - q) := by
  refine sum_congr rfl fun i _ => ?_
  simp only [rcStep, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, rcMask, rcBit]
  split <;> field_simp
  ring

theorem rcgs_transport {A : Type} {w : A → ℝ} {p : A → Prop} {c : ℝ} {F : Fintype A}
    (G : Fintype A) (h : @rcPr A G w p ≤ c) : @rcPr A F w p ≤ c := by
  rw [Subsingleton.elim F G]
  exact h

theorem rc_golf_spec {q s b : ℝ} (hq : 0 < q) (hq1 : q ≤ 1) (hs : 0 < s) (hb : 0 < b)
    {X : ι × κ → ℝ} (hx : RcSmall X b) :
    rcPr (rcBer q) (fun A : ι × κ → Bool => ¬ RcSpec (rcStep q A X) (32*s*b/q)) ≤
      rcErrM ι κ s := by
  unfold rcErrM
  rw [show 32*s*b/q = 4 * (8*s*b/q) by ring]
  -- Make the enumeration agree with rc_ber and rc_tail_sq on an abstract index type.
  let _ : DecidableEq (ι × κ) := Classical.typeDecidableEq _
  refine rcgs_transport (inferInstance : Fintype (ι × κ → Bool)) ?_
  refine rc_spec_prob (rc_ber (ι × κ) hq.le hq1) (fun A => rcStep q A X)
    (c := 8*s*b/q) (e := 2 * Real.exp (-(8*s^2))) (by positivity) (by positivity) ?_
  intro x y hxt hyt
  have hv : rcLen (rcTens x y) ≤ 1 := by
    rw [rc_len_tens]
    exact (mul_le_of_le_one_left (rc_len_nn y) hxt).trans hyt
  have mg : ∀ t : ℝ, rcE (rcCoin q) (fun z => Real.exp (t * (rcBit z - q))) ≤
      Real.exp (1/2 * t^2) := by
    intro t
    rw [show (1:ℝ)/2 * t^2 = t^2/2 by ring]
    exact rc_mgf_center hq.le hq1 t
  simp_rw [rcgs_step hq]
  refine (rc_tail_sq (rc_coin hq.le hq1) (fun z => rcBit z - q) mg _
    (show 0 ≤ 8*s*b/q by positivity) (show 0 < 1/2 * (b/q)^2 by positivity)
    (mul_le_mul_of_nonneg_left (rcgs_coeff hq hv hx) (by norm_num))).trans ?_
  apply mul_le_mul_of_nonneg_left _ zero_le_two
  apply Real.exp_le_exp.mpr
  calc
    _ = -(32*s^2) := by field_simp; ring
    _ ≤ _ := by linarith only [sq_nonneg s]

theorem rc_run_zero {P : Matrix (ι × κ) (ι × κ) ℝ} {X : ι × κ → ℝ} {q b s : ℝ}
    (hq : 0 < q) (hb : 0 < b) (hs : 0 < s) (hx : RcSmall X b) (B : ι × κ → Bool) :
    RcRun P X q b s 0 B := by
  refine ⟨0, rc_mask_zero B, ?_, ?_, ?_⟩
  · rw [rcQ, Matrix.mulVec_zero, sub_zero]
    exact rc_spec_mono rc_spec_zero (by positivity)
  · intro i
    rw [Pi.zero_apply, abs_zero]
    positivity
  · rwa [Matrix.mulVec_zero, sub_zero, pow_zero, div_one]

theorem rc_run_step {P : Matrix (ι × κ) (ι × κ) ℝ} {X : ι × κ → ℝ} {a q b s : ℝ}
    (hp : RcProj P a) (hc : ∀ Z c, 0 ≤ c → RcSpec Z c → RcSpec (rcQ P Z) c)
    (hq : 0 < q) (hb : 0 < b) (hs : 0 < s) (hx : RcSmall X b) (hr : P *ᵥ X = X)
    {A B : ι × κ → Bool} (hg : RcSpec (rcStep q A X) (32*s*b/q))
    {j : ℕ} (hy : RcRun P (-(P *ᵥ rcStep q A X)) q (b/4) s j B) :
    RcRun P X q b s (j+1) (rcMeet A B) := by
  obtain ⟨Y, hy0, hys, hyb, hyr⟩ := hy
  refine ⟨q⁻¹ • rcMask A X + Y, ?_, ?_, ?_, ?_⟩
  · funext i
    cases ha : A i
    · simpa [rcMeet, rcMask, ha] using congrFun hy0 i
    · simp [rcMeet, rcMask, ha]
  · have hqx : rcQ P X = 0 := by rw [← hr, rcQ, rc_p_id hp, sub_self]
    have hstep : rcQ P (q⁻¹ • rcMask A X) = rcQ P (rcStep q A X) := by
      calc
        _ = rcQ P (rcStep q A X + X) := by rw [rcStep, sub_add_cancel]
        _ = _ := by rw [rc_q_add, hqx, add_zero]
    rw [rc_q_add, hstep]
    refine rc_spec_mono (rc_spec_add (hc _ _ (by positivity) hg) hys) ?_
    rw [← add_div]
    apply div_le_div_of_nonneg_right _ hq.le
    linarith only [mul_nonneg hs.le hb.le]
  · have hm := rc_small_smul (rc_mask_bound A hb.le hx) q⁻¹
    rw [abs_of_nonneg (inv_nonneg.mpr hq.le), inv_mul_eq_div] at hm
    intro i
    refine (rc_small_add hm hyb i).trans ?_
    rw [← add_div]
    apply div_le_div_of_nonneg_right _ hq.le
    linarith only [hb]
  · rw [Matrix.mulVec_add, ← sub_sub, pow_succ, div_mul_eq_div_div_swap]
    rwa [rcStep, Matrix.mulVec_sub, hr, neg_sub] at hyr

theorem rc_run_prob {P : Matrix (ι × κ) (ι × κ) ℝ} {a q s t : ℝ}
    (hp : RcProj P a) (hc : ∀ Z c, 0 ≤ c → RcSpec Z c → RcSpec (rcQ P Z) c)
    (ha : 0 < a) (hq : 0 < q) (hq1 : q ≤ 1) (hs : 0 < s) (hbig : 20*t ≤ q/(128*a))
    (j : ℕ) {X : ι × κ → ℝ} {b : ℝ} (hb : 0 < b) (hx : RcSmall X b) (hr : P *ᵥ X = X) :
    rcPr (rcBer ((1-q)^j)) (fun B => ¬ RcRun P X q b s j B) ≤
      (j : ℝ) * (rcErrV (ι × κ) t + rcErrM ι κ s) := by
  -- Use the same enumeration of masks as the abstract Bernoulli lemmas.
  let _ : DecidableEq (ι × κ) := fun i j => Classical.propDecidable (i = j)
  refine rcgs_transport (inferInstance : Fintype (ι × κ → Bool)) ?_
  induction j generalizing X b with
  | zero =>
    simp [rcp_pr, rc_run_zero (P := P) hq hb hs hx]
  | succ j ih =>
    have hw := rc_ber (ι × κ) hq.le hq1
    have hp0 := sub_nonneg.mpr hq1
    have hv := rc_ber (ι × κ) (pow_nonneg hp0 j)
      (pow_le_one₀ hp0 (sub_le_self 1 hq.le))
    let Good := fun A => RcSmall (-(P *ᵥ rcStep q A X)) (b/4) ∧
      RcSpec (rcStep q A X) (32*s*b/q)
    have hspec : rcPr (rcBer q) (fun A => ¬ RcSpec (rcStep q A X) (32*s*b/q)) ≤
        rcErrM ι κ s := rcgs_transport _ (rc_golf_spec hq hq1 hs hb hx)
    have hbad : rcPr (rcBer q) (fun A => ¬ Good A) ≤ rcErrV (ι × κ) t + rcErrM ι κ s := by
      simp only [Good, not_and_or]
      exact (rc_prob_or hw _ _).trans (add_le_add (rc_detect hp ha hq hq1 hb hbig hx) hspec)
    have he : 0 ≤ (j : ℝ) * (rcErrV (ι × κ) t + rcErrM ι κ s) := by
      unfold rcErrV rcErrM
      positivity
    rw [pow_succ', Nat.cast_succ, add_mul, one_mul, add_comm (_ * _)]
    refine (rc_meet q ((1-q)^j) (fun B => ¬ RcRun P X q b s (j+1) B)).symm.le.trans ?_
    refine (rc_pr_cond hw hv Good _ he ?_).trans (add_le_add_left hbad _)
    intro A hA
    have hz : P *ᵥ (-(P *ᵥ rcStep q A X)) = -(P *ᵥ rcStep q A X) := by
      rw [Matrix.mulVec_neg, rc_p_id hp]
    refine (rc_prob_mono hv ?_).trans (ih (by positivity) hA.1 hz)
    intro B hfail hy
    exact hfail (rc_run_step hp hc hq hb hs hx hr hA.2 hy)

theorem rcno_law {w : Ω → ℝ} {v : ν → ℝ} (hw : RcLaw w) (hv : RcLaw v) :
    RcLaw (fun z : Ω × ν => w z.1 * v z.2) := by
  refine ⟨fun z => mul_nonneg (hw.1 z.1) (hv.1 z.2), ?_⟩
  simp only [Fintype.sum_prod_type, ← mul_sum, hv.2, mul_one, hw.2]

theorem rcno_transport {α : Type} {w v : α → ℝ} {A : α → α → Prop} {c : ℝ}
    {F : Fintype α} (G : Fintype α) (h : @rcPr2 α α G G w v A ≤ c) :
    @rcPr2 α α F F w v A ≤ c := by
  rw [Subsingleton.elim F G]
  exact h

theorem rcno_pair (p q : ℝ) (A : (ι → Bool) → (ι → Bool) → Prop) :
    rcPr2 (rcBer p) (rcBer q) A =
      rcPr (rcIID (fun z : Bool × Bool => rcCoin p z.1 * rcCoin q z.2))
        (fun t : ι → Bool × Bool => A (fun i => (t i).1) (fun i => (t i).2)) := by
  exact rc_joint (rcCoin p) (rcCoin q) (fun B z => if A B z then 1 else 0)

theorem rcno_mgf {h : ℝ} (hh : 16 ≤ h) (t : ℝ) :
    rcE (fun z : Bool × Bool => rcCoin (Real.exp (-h)) z.1 * rcCoin (1/2) z.2)
      (fun z => Real.exp (t * (rcBit z.1 * rcSign z.2))) ≤ Real.exp (2/h * t^2) := by
  rw [show 2/h * t^2 = 2*t^2/h by ring]
  refine le_trans (le_of_eq ?_) (rc_mgf_sparse hh t)
  simp only [rcE, Fintype.sum_prod_type, mul_sum, mul_assoc]

theorem rcno_exp {h : ℝ} (hh : 262144 ≤ h) (s : ℝ) :
    -((s/64)^2) / (4*(2/h)) ≤ -(8*s^2) := by
  have hp : 0 < h := by linarith
  calc
    _ = -(h*s^2)/32768 := by field_simp; ring
    _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_right hh (sq_nonneg s)]

theorem rc_noise {h s : ℝ} (hh : 262144 ≤ h) (hs : 0 < s) :
    rcPr2 (rcBer (Real.exp (-h))) (rcBer (1/2))
      (fun B z : ι × κ → Bool => ¬ RcSpec (rcNoise B z) (s/16)) ≤ rcErrM ι κ s := by
  have hp : 0 < h := by linarith
  have hw := rcno_law
    (rc_coin (Real.exp_pos (-h)).le (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hp.le)))
    (rc_coin (p := 1/2) (by norm_num) (by norm_num))
  let _ : DecidableEq (ι × κ) := Classical.typeDecidableEq _
  refine rcno_transport (inferInstance : Fintype (ι × κ → Bool)) ?_
  refine (rcno_pair (ι := ι × κ) (Real.exp (-h)) (1/2)
    (fun B z => ¬ RcSpec (rcNoise B z) (s/16))).le.trans ?_
  rw [show s/16 = 4*(s/64) by ring]
  refine rc_spec_prob (rc_iid (ι × κ) hw)
    (fun p => rcNoise (fun i => (p i).1) (fun i => (p i).2))
    (c := s/64) (e := 2*Real.exp (-(8*s^2))) (by positivity) (by positivity) ?_
  intro x y hx hy
  have hc : rcLen (rcTens x y) ≤ 1 := by
    rw [rc_len_tens]
    exact (mul_le_of_le_one_left (rc_len_nn y) hx).trans hy
  have hb : 2/h * rcLen (rcTens x y)^2 ≤ 2/h :=
    mul_le_of_le_one_right (by positivity) (pow_le_one₀ (rc_len_nn _) hc)
  have hX (B z : ι × κ → Bool) : rcNoise B z = fun i => rcBit (B i) * rcSign (z i) := by
    funext i
    simp [rcNoise, rcMask, rcBit, ite_mul]
  simp only [hX]
  refine (rc_tail_sq hw (fun z => rcBit z.1 * rcSign z.2)
    (rcno_mgf (h := h) (by linarith)) (rcTens x y)
    (u := s/64) (by positivity) (by positivity) hb).trans ?_
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (rcno_exp hh s)) zero_le_two

-- Once the support is fixed, the test at a net point is a signed sum.
theorem rcco_tail {s : ℝ} (hs : 0 < s) (c : ι → ℝ) (hc : rcLen c ≤ 1/1023) :
    rcPr (rcBer (1/2)) (fun z : ι → Bool => s/64 < |c ⬝ᵥ (fun i => rcSign (z i))|) ≤
      2 * Real.exp (-(8*s^2)) := by
  have hm : ∀ t : ℝ, rcE (rcCoin (1/2)) (fun z => Real.exp (t * rcSign z)) ≤
      Real.exp ((1/2) * t^2) := by
    intro t
    rw [show (1/2 : ℝ) * t^2 = t^2/2 by ring]
    exact rc_mgf_flip t
  have hb : (1/2) * rcLen c ^ 2 ≤ 1/(2*1023^2) := by
    calc
      _ ≤ (1/2 : ℝ) * (1/1023)^2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (rc_len_nn c) hc 2) (by norm_num)
      _ = _ := by norm_num
  refine le_trans (rc_tail_sq (rc_coin (by norm_num) (by norm_num)) rcSign hm c
    (show 0 ≤ s/64 by positivity) (by norm_num) hb) ?_
  apply mul_le_mul_of_nonneg_left _ zero_le_two
  apply Real.exp_le_exp.mpr
  calc
    _ = -((1046529/8192)*s^2) := by ring
    _ ≤ _ := neg_le_neg (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg s))

theorem rcco_transport {A : Type} {w : A → ℝ} {p : A → Prop} {c : ℝ} {F : Fintype A}
    (G : Fintype A) (h : @rcPr A G w p ≤ c) : @rcPr A F w p ≤ c := by
  rw [Subsingleton.elim F G]
  exact h

theorem rc_correct {P : Matrix (ι × κ) (ι × κ) ℝ} {a s : ℝ} (hp : RcProj P a)
    {B : ι × κ → Bool} (ha : RcAngle P B) {T : (ι × κ → ℝ) → ι × κ → ℝ}
    (ht : RcSolve P B T) (hs : 0 < s) :
    rcPr (rcBer (1/2)) (fun z => ¬ RcSpec (T (rcNoise B z) - rcNoise B z) (s/16)) ≤
      rcErrM ι κ s := by
  rw [show s/16 = 4 * (s/64) by ring, rcErrM]
  let _ : DecidableEq (ι × κ) := Classical.typeDecidableEq _
  refine rcco_transport (inferInstance : Fintype (ι × κ → Bool)) ?_
  refine rc_spec_prob (rc_ber (ι × κ) (p := 1/2) (by norm_num) (by norm_num))
    (fun z => T (rcNoise B z) - rcNoise B z)
    (c := s/64) (e := 2 * Real.exp (-(8*s^2))) (by positivity) (by positivity) ?_
  intro x y hx hy
  let c := rcMask B (T (rcTens x y) - rcTens x y)
  have hc : rcLen c ≤ 1/1023 := by
    refine (rc_mask_len B _).trans ((rc_solve_diff hp ha ht _).trans ?_)
    rw [rc_len_tens]
    exact div_le_div_of_nonneg_right
      ((mul_le_of_le_one_left (rc_len_nn y) hx).trans hy) (by norm_num)
  have he (z : ι × κ → Bool) :
      rcTens x y ⬝ᵥ (T (rcNoise B z) - rcNoise B z) = c ⬝ᵥ (fun i => rcSign (z i)) := by
    unfold c
    rw [dotProduct_sub, ← rc_solve_dot hp ht, ← sub_dotProduct, rc_mask_dot, rcNoise]
  simp_rw [he]
  exact rcco_tail hs c hc

theorem rcof_support {P : Matrix ι ι ℝ} {B : ι → Bool}
    {T : (ι → ℝ) → ι → ℝ} (ht : RcSolve P B T) (z : ι → Bool) :
    rcMask (rcNot B) (T (rcNoise B z)) = 0 := by
  have h := congrArg (rcMask (rcNot B)) (ht (rcNoise B z))
  rw [rc_mask_sub, rcOper, rc_mask_not, sub_zero, rcNoise, rc_mask_not] at h
  exact h

theorem rc_off {P : Matrix ι ι ℝ} {a t : ℝ} (hp : RcProj P a) {B : ι → Bool}
    (ha : RcAngle P B) {T : (ι → ℝ) → ι → ℝ} (ht : RcSolve P B T)
    (apos : 0 < a) (htb : 20*t ≤ 1/(128*a)) :
    rcPr (rcBer (1/2)) (fun z =>
      ¬ RcSmall (rcMask (rcNot B) (rcQ P (T (rcNoise B z)))) (1/4)) ≤ rcErrV ι t := by
  let c := fun i => rcMask B (T (P i))
  let F := fun (i : ι) (z : ι → Bool) => 1/4 < |c i ⬝ᵥ (fun j => rcSign (z j))|
  have hw := rc_ber ι (p := 1/2) (by norm_num) (by norm_num)
  refine le_trans (rc_prob_mono hw ?_) (le_trans (rc_prob_exists hw F) ?_)
  · intro z hz
    by_contra hn
    apply hz
    rw [rcQ, rc_mask_sub, rcof_support ht, zero_sub]
    have hsmall : RcSmall (P *ᵥ T (rcNoise B z)) (1/4) := by
      intro i
      change |P i ⬝ᵥ T (rcNoise B z)| ≤ 1/4
      rw [← rc_solve_dot hp ht, rcNoise, ← rc_mask_dot]
      exact le_of_not_gt (fun h => hn ⟨i, h⟩)
    intro i
    rw [Pi.neg_apply, abs_neg]
    exact rc_mask_bound (rcNot B) (by norm_num) hsmall i
  · have hmg : ∀ s : ℝ, rcE (rcCoin (1/2)) (fun z => Real.exp (s * rcSign z)) ≤
        Real.exp (1/2 * s^2) := by
      intro s
      rw [show 1/2 * s^2 = s^2/2 by ring]
      exact rc_mgf_flip s
    calc
      _ ≤ ∑ _i : ι, 2 * Real.exp (-(20*t)) := by
        apply sum_le_sum
        intro i _
        have hl : rcLen (c i) ≤ 2 * rcLen (P i) :=
          (rc_mask_len _ _).trans (rc_solve_len hp ha ht (P i))
        have hb : 1/2 * rcLen (c i) ^ 2 ≤ 2*a := by
          linarith only [pow_le_pow_left₀ (rc_len_nn (c i)) hl 2, rc_p_row hp i]
        refine le_trans (rc_tail_sq (rc_coin (by norm_num) (by norm_num)) rcSign hmg
          (c i) (u := 1/4) (by norm_num) (by positivity) hb) ?_
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        apply Real.exp_le_exp.mpr
        rw [show -((1/4 : ℝ)^2)/(4*(2*a)) = -(1/(128*a)) by field_simp; ring]
        exact neg_le_neg htb
      _ = rcErrV ι t := by rw [sum_const, card_univ, nsmul_eq_mul, rcErrV]

theorem rcspr_law {α : Type} {F G : Fintype α} {w : α → ℝ} (h : @RcLaw α F w) :
    @RcLaw α G w := by
  rw [Subsingleton.elim G F]
  exact h

-- The first spectral estimate uses both sources of randomness. Only the
-- remaining error is bounded uniformly after fixing the support.
theorem rcspr_split {w : Ω → ℝ} {v : ν → ℝ} (hw : RcLaw w) (hv : RcLaw v)
    (F G : Ω → ν → Prop) {e d : ℝ}
    (hF : rcPr2 w v (fun B z => ¬ F B z) ≤ e)
    (hG : ∀ B, rcPr v (fun z => G B z ∧ F B z) ≤ d) :
    rcPr2 w v G ≤ e + d := by
  refine le_trans ?_ ((rc_pr_both hw hv (fun B z => ¬ F B z)
    (fun B z => G B z ∧ F B z)).trans (add_le_add hF ?_))
  · unfold rcPr2 rcE
    apply sum_le_sum
    intro B _
    apply mul_le_mul_of_nonneg_left _ (hw.1 B)
    apply rc_prob_mono hv
    intro z hz
    exact or_iff_not_imp_left.mpr fun hf => ⟨hz, not_not.mp hf⟩
  · calc
      _ ≤ ∑ B, w B * d := sum_le_sum fun B _ => mul_le_mul_of_nonneg_left (hG B) (hw.1 B)
      _ = d := by rw [← sum_mul, hw.2, one_mul]

theorem rcspr_fixed {P : Matrix (ι × κ) (ι × κ) ℝ} {a s t : ℝ} (hp : RcProj P a)
    (hc : ∀ Z c, 0 ≤ c → RcSpec Z c → RcSpec (rcQ P Z) c)
    (ha : 0 < a) (hs : 0 < s) (htb : 20*t ≤ 1/(128*a))
    (hv : RcLaw (rcBer (1/2) : (ι × κ → Bool) → ℝ)) (B : ι × κ → Bool) :
    rcPr (rcBer (1/2)) (fun z =>
      (RcAngle P B ∧ ¬ RcSparse P s⁻¹ B z) ∧ RcSpec (rcNoise B z) (s/16)) ≤
        rcErrV (ι × κ) t + rcErrM ι κ s := by
  by_cases hb : RcAngle P B
  · obtain ⟨T, hT⟩ := rc_solve hp hb
    have ho := rcco_transport (F := (inferInstance : Fintype (ι × κ → Bool))) _
      (rc_off hp hb hT ha htb)
    have hr := rc_correct hp hb hT hs
    refine (rc_prob_mono hv ?_).trans ((rc_prob_or hv _ _).trans (add_le_add ho hr))
    intro z hz
    by_contra h
    exact hz.1.2 (rc_sparse_build hp hc hT hs hz.2
      (Classical.byContradiction fun hr' => h (Or.inr hr'))
      (Classical.byContradiction fun ho' => h (Or.inl ho')))
  · simp only [hb, false_and, rcPr, rcE, ite_false, mul_zero, sum_const_zero]
    unfold rcErrV rcErrM
    positivity

theorem rc_sparse_prob {P : Matrix (ι × κ) (ι × κ) ℝ} {a s t : ℝ} (hp : RcProj P a)
    (hc : ∀ Z c, 0 ≤ c → RcSpec Z c → RcSpec (rcQ P Z) c)
    (ha : 0 < a) (hs : 0 < s) (htb : 20*t ≤ 1/(128*a)) :
    rcPr2 (rcBer rcP) (rcBer (1/2)) (fun B z => RcAngle P B ∧ ¬ RcSparse P s⁻¹ B z) ≤
      rcErrV (ι × κ) t + 2 * rcErrM ι κ s := by
  have hw : RcLaw (rcBer rcP : (ι × κ → Bool) → ℝ) :=
    rcspr_law (rc_ber (ι × κ) (Real.exp_pos (-262144)).le (Real.exp_le_one_iff.mpr (by norm_num)))
  have hv : RcLaw (rcBer (1/2) : (ι × κ → Bool) → ℝ) :=
    rcspr_law (rc_ber (ι × κ) (p := 1/2) (by norm_num) (by norm_num))
  refine le_trans (rcspr_split hw hv (fun B z => RcSpec (rcNoise B z) (s/16))
    (fun B z => RcAngle P B ∧ ¬ RcSparse P s⁻¹ B z)
    (rc_noise (h := 262144) le_rfl hs) (rcspr_fixed hp hc ha hs htb hv)) ?_
  exact le_of_eq (by ring)

theorem rc_joint_estimate {P : Matrix (ι × κ) (ι × κ) ℝ} {L M : ι × κ → ℝ}
    {s t n : ℝ} (hi : (Fintype.card ι : ℝ) ≤ n) (hj : (Fintype.card κ : ℝ) ≤ n)
    (hn : 8 ≤ n) (hs : 0 < s) (hsn : s^2 = n) (ht : t = Real.log n) (ht1 : 1 ≤ t)
    (hg : RcGeom P L M (rcAlpha t) (rcU s t)) :
    rcPr2 (rcBer rcP) (rcBer (1/2)) (fun B z => ¬ (RcAngle P B ∧ RcDual P M s⁻¹ B z)) ≤
      ((16 : ℝ) + 16 * (Nat.factorial 12 : ℝ)) / n^10 := by
  have geom := hg
  obtain ⟨hp,hjfix,_,hb,_,hc,_⟩ := hg
  obtain ⟨hq, hq1, _, hbig⟩ := rc_rate ht1
  obtain ⟨ha, hqa⟩ := rc_num_a ht1
  obtain ⟨hk, hk1, hbnd⟩ := rc_num_k ht1
  have hp1 : rcP ≤ 1 := by linarith only [rc_num_pos.2]
  have hh := (rc_num_run hs ht1 hq hbig).1
  refine rc_join hi hj hn hs hsn ht ht1 geom ?_ ?_ ?_
  · have angle := rc_angle hp ha rc_num_pos.1.le hp1 _ hk hk1 hbnd
    convert angle using 2
  · exact rc_run_prob hp hc ha hq hq1 hs hqa (rcJ t) hh hb hjfix
  · exact rc_sparse_prob hp hc ha hs
      (hqa.trans (div_le_div_of_nonneg_right hq1 (by positivity)))


theorem rc_unit (m : ℕ) (F : Finset ι → Prop) : rcUniform m F ≤ 1 := by
  unfold rcUniform
  apply div_le_of_le_mul₀ (by positivity) (by norm_num)
  rw [one_mul]
  exact_mod_cast card_filter_le _ _

noncomputable def rcBudget : ℝ := 16 + 16 * (Nat.factorial 12 : ℝ)
noncomputable def rcC : ℝ := max (8^10 : ℝ) (rcBudget / (rcP/4))

theorem rc_cancel {n u : ℝ} (hn : 0 < n) (h : rcP/4 * u ≤ rcBudget / n^10) :
    u ≤ rcC / n^10 := by
  have hp : 0 < rcP/4 := div_pos rc_num_pos.1 (by norm_num)
  apply (le_div_iff₀ (pow_pos hn _)).mpr
  apply le_trans _ (le_max_right _ _)
  apply (le_div_iff₀ hp).mpr
  rw [mul_comm _ (rcP / 4), ← mul_assoc]
  exact (le_div_iff₀ (pow_pos hn _)).mp h

set_option maxHeartbeats 900000 in
theorem prove_claim_1 : claim_1 := by
  have hC : (8:ℝ)^10 ≤ rcC := le_max_left _ _
  have hP : rcP ≤ 1 := by linarith only [rc_num_pos.2]
  refine ⟨rcC, rcRank, rcP / 4, lt_of_lt_of_le (by norm_num) hC,
    by unfold rcRank; norm_num, div_pos rc_num_pos.1 (by norm_num), by linarith only [hP], ?_⟩
  intro n₁ n₂ r m hi hj U V σ μ S hu hv hσ hμ h1 h2 h3 hr hm
  let n := rcLong (Fin n₁) (Fin n₂)
  have hnl : (Fintype.card (Fin n₁) : ℝ) ≤ n := le_max_left _ _
  have hnr : (Fintype.card (Fin n₂) : ℝ) ≤ n := le_max_right _ _
  have hi' : 0 < Fintype.card (Fin n₁) := by simpa using hi
  have hj' : 0 < Fintype.card (Fin n₂) := by simpa using hj
  have hn : 0 < n := lt_of_lt_of_le (Nat.cast_pos.mpr hi') hnl
  by_cases h8 : 8 ≤ n
  · let s := Real.sqrt n
    let t := Real.log n
    have hs : 0 < s := Real.sqrt_pos.2 hn
    have hs2 : s^2 = n := Real.sq_sqrt hn.le
    have htl : 1 ≤ t := (Real.le_log_iff_exp_le hn).mpr
      (le_trans (by linarith only [Real.exp_one_lt_d9]) h8)
    have hsl : 1 < s := by nlinarith only [hs2,hs,h8]
    obtain ⟨hα,hb⟩ := rc_num_geom (Fin n₁) (Fin n₂) hi' hj' hs hs2 htl rfl
      (r := μ * r) (by positivity) hr
    rw [Fintype.card_fin, Fintype.card_fin] at hα hb
    have g := rc_geom (a := rcAlpha t) (b := rcU s t) hu hv hσ h1 h2 hα
      (fun i => (h3 i).trans hb)
    have hne : 0 < Fintype.card (Fin n₁ × Fin n₂) := by
      rw [Fintype.card_prod]
      exact Nat.mul_pos hi' hj'
    have hmc : (m:ℝ) ≤ rcP/4 * (Fintype.card (Fin n₁ × Fin n₂):ℝ) := by
      simpa only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul] using hm
    apply rc_cancel hn
    exact (rc_conclude g (inv_pos.mpr hs) (inv_lt_one_of_one_lt₀ hsl)
      S hne rc_num_pos.1 hP hmc).trans (rc_joint_estimate hnl hnr h8 hs hs2 rfl htl g)
  · refine (rc_unit _ _).trans ?_
    apply (le_div_iff₀ (pow_pos hn 10)).mpr
    rw [one_mul]
    exact le_trans (pow_le_pow_left₀ hn.le (le_of_not_ge h8) 10) hC

end Audit.A11234
