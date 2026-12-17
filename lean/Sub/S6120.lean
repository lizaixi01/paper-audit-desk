import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Field.Defs
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Bool.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.SplitIfs
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Audit.A4405

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S6120

open Audit.A4405

private def cubeMatFlip {n : ℕ} (i : Fin n) (x : CubeV n) : CubeV n :=
  fun j => if j = i then !(x j) else x j

private theorem cubeMatInv {n : ℕ} (i : Fin n) (x : CubeV n) :
    cubeMatFlip i (cubeMatFlip i x) = x := by
  funext j
  by_cases h : j = i <;> simp [cubeMatFlip, h]

private theorem cubeMatComm {n : ℕ} (i j : Fin n) (x : CubeV n) :
    cubeMatFlip i (cubeMatFlip j x) = cubeMatFlip j (cubeMatFlip i x) := by
  funext k
  simp only [cubeMatFlip]
  split_ifs <;> rfl

private theorem cubeMatDiff {n : ℕ} (x y : CubeV n) (i : Fin n) :
    cubeMatFlip i x = y ↔ (Finset.univ.filter fun j => x j ≠ y j) = {i} := by
  constructor
  · rintro rfl
    ext j
    by_cases h : j = i <;> simp [cubeMatFlip, h]
  · intro h
    funext j
    have hj : x j ≠ y j ↔ j = i := by
      simpa only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        using (Finset.ext_iff.mp h j)
    by_cases he : j = i
    · simp only [cubeMatFlip, ite_eq_left he]
      exact Bool.not_eq_iff.mpr (hj.mpr he)
    · simp only [cubeMatFlip, ite_eq_right he]
      exact not_not.mp (mt hj.mp he)

private def cubeMatStep {n : ℕ} {K : Type} [Field K] (w : Fin n → K) (i : Fin n) :
    Matrix (CubeV n) (CubeV n) K :=
  Matrix.of fun x y => if cubeMatFlip i x = y then w i else 0

private theorem cubeMatProd {n : ℕ} {K : Type} [Field K] (w : Fin n → K)
    (i j : Fin n) (x y : CubeV n) :
    (cubeMatStep w i * cubeMatStep w j) x y =
      if cubeMatFlip j (cubeMatFlip i x) = y then w i * w j else 0 := by
  rw [Matrix.mul_apply, Finset.sum_eq_single_of_mem (cubeMatFlip i x) (Finset.mem_univ _)]
  · simp [cubeMatStep, mul_ite]
  · intro z _ hz
    simp [cubeMatStep, Ne.symm hz]

private theorem cubeMatSquare {n : ℕ} {K : Type} [Field K] [CharP K 2]
    (w : Fin n → K) (s : Finset (Fin n)) (x y : CubeV n) :
    ((∑ i ∈ s, cubeMatStep w i) * (∑ i ∈ s, cubeMatStep w i)) x y =
      if x = y then (∑ i ∈ s, w i) * (∑ i ∈ s, w i) else 0 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hc : (∑ j ∈ s, cubeMatStep w j) * cubeMatStep w i =
        cubeMatStep w i * (∑ j ∈ s, cubeMatStep w j) := by
      rw [Matrix.sum_mul, Matrix.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      ext u v
      rw [cubeMatProd, cubeMatProd, cubeMatComm i j, mul_comm (w j)]
    rw [Finset.sum_insert hi, Finset.sum_insert hi, CharTwo.add_mul_self,
      Matrix.mul_add, Matrix.add_mul, Matrix.add_mul, hc]
    simp only [Matrix.add_apply, cubeMatProd, cubeMatInv, ih, add_assoc, CharTwo.add_cancel_left]
    by_cases h : x = y <;> simp [h]

theorem cubeBuild {n : ℕ} {K : Type} [Field K] [CharP K 2] (w : Fin n → K)
    (hnz : ∀ i, w i ≠ 0) (hz : ∑ i, w i = 0) :
    ∃ M : Matrix (CubeV n) (CubeV n) K, M * M = 0 ∧ (∀ x y, M x y = M y x) ∧
      (∀ x y, M x y ≠ 0 ↔ CubeAdj x y) := by
  refine ⟨∑ i, cubeMatStep w i, ?_, ?_, ?_⟩
  · ext x y
    simp [cubeMatSquare, hz]
  · intro x y
    rw [Matrix.sum_apply, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    have he : cubeMatFlip i x = y ↔ cubeMatFlip i y = x := by
      constructor
      · rintro rfl
        exact cubeMatInv i x
      · rintro rfl
        exact cubeMatInv i y
    simp only [cubeMatStep, Matrix.of_apply, he]
  · intro x y
    rw [Matrix.sum_apply, CubeAdj, Finset.card_eq_one]
    constructor
    · intro h
      by_contra he
      apply h
      refine Finset.sum_eq_zero fun i _ => ?_
      have hi : cubeMatFlip i x ≠ y := fun e => he ⟨i, (cubeMatDiff x y i).mp e⟩
      simp [cubeMatStep, hi]
    · rintro ⟨i, hi⟩
      rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
      · simpa [cubeMatStep, (cubeMatDiff x y i).mpr hi] using hnz i
      · intro j _ hji
        have hj : cubeMatFlip j x ≠ y := by
          intro e
          exact hji (Finset.singleton_injective (((cubeMatDiff x y j).mp e).symm.trans hi))
        simp [cubeMatStep, hj]

open Audit.A4405

theorem cubeDet {n : ℕ} {K : Type} [Field K] [CharP K 2]
    (M : Matrix (CubeV n) (CubeV n) K)
    (hsymm : ∀ x y, M x y = M y x)
    (hsupp : ∀ x y, M x y ≠ 0 ↔ CubeAdj x y)
    (s : Finset (CubeV n)) (hu : HasUniquePerfectMatching n s) :
    (M.submatrix (fun x : ↥s => x.val) (fun x : ↥s => x.val)).det ≠ 0 := by
  classical
  obtain ⟨f, hf, huniq⟩ := hu
  let μ : Equiv.Perm ↥s := ⟨f, f, hf.1, hf.1⟩
  have hμ : μ⁻¹ = μ := rfl
  let w (σ : Equiv.Perm ↥s) : K := ∏ x : ↥s, M x.val (σ x).val
  have hw (σ : Equiv.Perm ↥s) : w σ ≠ 0 ↔ ∀ x : ↥s, CubeAdj x.val (σ x).val := by
    simp only [w, Finset.prod_ne_zero_iff, Finset.mem_univ, forall_true_left, hsupp]
  have hinv (σ : Equiv.Perm ↥s) : w σ = w σ⁻¹ := by
    unfold w
    apply Fintype.prod_equiv σ
    intro x
    rw [show σ⁻¹ (σ x) = x from σ.symm_apply_apply x]
    exact hsymm _ _
  -- Outside the unique matching, inversion pairs all nonzero terms.
  have hrest : ∑ σ ∈ Finset.univ.erase μ, w σ = 0 := by
    refine Finset.sum_involution (fun σ _ => σ⁻¹) ?_ ?_ ?_ (fun σ _ => inv_inv σ)
    · intro σ _
      rw [← hinv σ, CharTwo.add_self_eq_zero]
    · intro σ hσ hn he
      have ha := (hw σ).mp hn
      have hm : IsPerfectMatchingOn n s σ := by
        refine ⟨fun x => ?_, fun x hx => ?_, ha⟩
        · exact (congrArg (fun τ : Equiv.Perm ↥s => τ (σ x)) he.symm).trans
            (σ.symm_apply_apply x)
        · have hx' := ha x
          rw [hx] at hx'
          simp [CubeAdj] at hx'
      exact (Finset.mem_erase.mp hσ).1 (Equiv.ext fun x => congrFun (huniq σ hm) x)
    · intro σ hσ
      refine Finset.mem_erase.mpr ⟨fun he => ?_, Finset.mem_univ _⟩
      apply (Finset.mem_erase.mp hσ).1
      exact (inv_inv σ).symm.trans ((congrArg Inv.inv he).trans hμ)
  have hdet : (M.submatrix (fun x : ↥s => x.val) (fun x : ↥s => x.val)).det =
      ∑ σ : Equiv.Perm ↥s, w σ := by
    rw [Matrix.det_apply']
    refine Finset.sum_congr rfl ?_
    intro σ _
    have hsign : ((Equiv.Perm.sign σ : ℤ) : K) = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;>
        simp [h, CharTwo.neg_one_eq_one]
    rw [hsign, one_mul]
    unfold w
    exact Finset.prod_congr rfl fun x _ => hsymm (σ x).val x.val
  rw [hdet, ← Finset.sum_erase_add Finset.univ w (Finset.mem_univ μ), hrest, zero_add]
  exact (hw μ).mpr hf.2.2

open Audit.A4405

theorem cubeBound {n : ℕ} (hn : 2 ≤ n) {K : Type} [Field K]
    (M : Matrix (CubeV n) (CubeV n) K) (hM : M * M = 0)
    (s : Finset (CubeV n))
    (hd : (M.submatrix (fun x : ↥s => x.val) (fun x : ↥s => x.val)).det ≠ 0) :
    s.card ≤ 2 ^ (n - 1) := by
  have hs := Matrix.rank_submatrix_le M (fun x : ↥s => x.val) (fun x : ↥s => x.val)
  rw [Matrix.rank_of_det_ne_zero hd, Fintype.card_coe] at hs
  have hr := Matrix.rank_add_rank_le_card_of_mul_eq_zero hM
  have hc : Fintype.card (CubeV n) = 2 ^ (n - 1) * 2 := by
    unfold CubeV
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      ← pow_succ, Nat.sub_add_cancel (show 1 ≤ n by omega)]
  rw [hc] at hr
  omega

theorem cubeWeights {n : ℕ} (hn : 2 ≤ n) (K : Type) [Field K] [Infinite K] :
    ∃ w : Fin n → K, (∀ i, w i ≠ 0) ∧ ∑ i, w i = 0 := by
  classical
  let a : Fin n := ⟨0, by omega⟩
  let b : Fin n := ⟨1, by omega⟩
  have hab : a ≠ b := by simp [a,b]
  let u (i : Fin n) : K := if i = a ∨ i = b then 0 else 1
  let t := ∑ i, u i
  obtain ⟨x, hx⟩ := Infinite.exists_notMem_finset ({0, -t} : Finset K)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
  refine ⟨fun i => (if i = a then x else 0) + (if i = b then -(x + t) else 0) + u i, ?_, ?_⟩
  · intro i
    by_cases hi : i = a
    · subst i
      simpa [hab,u] using hx.1
    by_cases hj : i = b
    · subst i
      have hv : x + t ≠ 0 := fun h => hx.2 (eq_neg_of_add_eq_zero_left h)
      simpa [Ne.symm hab,u] using (neg_ne_zero.mpr hv)
    simp [hi,hj,u]
  · rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    change x + -(x+t) + t = 0
    rw [neg_add, ← add_assoc, add_neg_cancel, zero_add, neg_add_cancel]

theorem solution : Audit.A4405.claim_2 := by
  intro n hn s hu
  obtain ⟨w, hw, hsum⟩ := cubeWeights hn (AlgebraicClosure (ZMod 2))
  obtain ⟨M, hz, hsym, hs⟩ := cubeBuild w hw hsum
  exact cubeBound hn M hz s (cubeDet M hsym hs s hu)

end Sub.S6120
