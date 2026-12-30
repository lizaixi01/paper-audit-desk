import Mathlib
import Audit.A3629
import Audit.A3629s14

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3629s14

open Audit.A3629
open Audit.A3629s14 (isLoopyIrred isMoorePenrose eVec embB perturbW quadForm
  accompanying outerProd)

private theorem adjRule {n : ℕ} (Q A : Matrix (Fin n) (Fin n) ℝ)
    (h : ∀ i j : Fin n, Q i j = if i = j then ∑ x : Fin n, A i x else -A i j) :
    ∀ i, ∑ j, Q i j = A i i := by
  intro i
  have e (j : Fin n) : Q i j = (if i = j then A i i + ∑ k, A i k else 0) - A i j := by
    rw [h]; split_ifs with he <;> simp_all only [he, add_sub_cancel_left, zero_sub]
  simp only [e, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true,
    add_sub_cancel_right]

private theorem graphRel {n : ℕ} (Q A : Matrix (Fin n) (Fin n) ℝ)
    (sym : Q.IsSymm) (neg : ∀ i j : Fin n, i ≠ j → Q i j = -A i j) :
    (graphOf Q).Adj = (fun i j => i ≠ j ∧ 0 < A i j) := by
  funext i j
  change (i ≠ j ∧ Q i j < 0 ∧ Q j i < 0) = _
  by_cases k : i = j
  · simp [k]
  rw [sym.apply i j, neg i j k]
  simp

private theorem asAdj {n : ℕ} (hn : 0 < n) (Q : Matrix (Fin n) (Fin n) ℝ) :
    IsIrreducibleLaplacian Q ↔ isLoopyIrred Q := by
  constructor
  · rintro ⟨⟨sym, neg, row⟩, connected⟩
    have edge (i j : Fin n) (k : i ≠ j) : Q i j = -adjOf Q i j := by
      simp [adjOf,k]
    refine ⟨adjOf Q, ?_, ?_, ?_, ?_⟩
    · ext i j
      by_cases k : i = j
      · subst i; rfl
      simp [adjOf,k,(Ne.symm k),sym.apply i j]
    · intro i j
      by_cases k : i = j
      · simpa only [adjOf,k, if_true] using row j
      simpa [adjOf,k] using neg i j k
    · intro i j
      split_ifs with k
      · subst j
        have e (t : Fin n) : adjOf Q i t =
            (if i = t then (∑ l, Q i l) + Q i i else 0) - Q i t := by
          by_cases hit : i = t
          · subst t; simp [adjOf]
          simp [adjOf,hit]
        simp [e, Finset.sum_sub_distrib]
      exact edge i j k
    · intro i j
      rw [← graphRel Q (adjOf Q) sym edge, ← SimpleGraph.reachable_iff_reflTransGen]
      exact connected.preconnected i j
  · rintro ⟨A, hs, ha, h, rel⟩
    have off (i j : Fin n) (k : i ≠ j) : Q i j = -A i j := (h i j).trans (if_neg k)
    have sym : Q.IsSymm := by
      ext i j
      change Q j i = Q i j
      by_cases k : i = j
      · rw [k]
      rw [off i j k, off j i (Ne.symm k), (show A j i = A i j from congrFun (congrFun hs i) j)]
    refine ⟨⟨sym, fun i j k => ?_, fun i => ?_⟩, ?_⟩
    · rw [off i j k]; exact neg_nonpos.mpr (ha i j)
    · rw [adjRule Q A h]; exact ha i i
    · rw [SimpleGraph.connected_iff]
      refine ⟨fun i j => ?_, ⟨⟨0,hn⟩⟩⟩
      rw [SimpleGraph.reachable_iff_reflTransGen, graphRel Q A sym off]
      exact rel i j

private theorem unitWhen {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (irr : IsIrreducibleLaplacian Q) (h : IsStrictlyLoopyLaplacian Q) :
    IsUnit Q.det := by
  have pd := Audit.A3629.strictlyLoopy_posDef Q irr h
  exact (Matrix.isUnit_iff_isUnit_det Q).mp (pd.posSemidef.posDef_iff_isUnit.mp pd)

private theorem looplessWhen {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (irr : IsIrreducibleLaplacian Q) (h : ¬ IsStrictlyLoopyLaplacian Q) :
    IsLooplessLaplacian Q :=
  ⟨irr.1, fun i => le_antisymm (le_of_not_gt (fun p => h ⟨irr.1, i,p⟩)) (irr.1.2.2 i)⟩

private theorem mpWhen {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (irr : IsIrreducibleLaplacian Q) : isMoorePenrose Q (moorePenrose Q) := by
  by_cases h : IsStrictlyLoopyLaplacian Q
  · rw [Audit.A3629.moorePenrose_eq_inv Q (unitWhen irr h)]
    exact Audit.A3629.isMoorePenrose_inv Q (unitWhen irr h)
  exact (Audit.A3629.loopless_moorePenrose_props Q irr (looplessWhen irr h)).1

private theorem den {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (w : Fin n → ℝ) (d : ℝ) (h : IsUnit Q.det)
    (h' : IsUnit (Q + d • Matrix.vecMulVec w w).det) :
    1 + d * dotProduct w (Q⁻¹.mulVec w) ≠ 0 := by
  let z := Q⁻¹.mulVec w
  have hz : Q.mulVec z = w := by
    rw [show z = Q⁻¹.mulVec w from rfl, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv Q h, Matrix.one_mulVec]
  intro bad
  have v : (Q + d • Matrix.vecMulVec w w).mulVec z = 0 := by
    have aux : (Matrix.vecMulVec w w).mulVec z = dotProduct w z • w := by
      rw [Matrix.vecMulVec_mulVec]; simp
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, aux, hz, smul_smul]
    have h1 : 1 + d * dotProduct w z = 0 := bad
    calc
      _ = (1 + d * dotProduct w z) • w := by rw [add_smul, one_smul]
      _ = _ := by rw [h1,zero_smul]
  have inj := (Matrix.mulVec_injective_iff_isUnit (A := Q + d • Matrix.vecMulVec w w)).mpr
    ((Matrix.isUnit_iff_isUnit_det _).mpr h')
  have h0 : z = 0 := inj (by rw [v, Matrix.mulVec_zero])
  have result : 1 + d * dotProduct w z = 0 := bad
  simp [h0] at result

private def displacement {n : ℕ} (p q : Fin n) : Fin n → ℝ :=
  Pi.single p 1 - Pi.single q 1

private theorem denWhole {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (i j : Fin n) (d : ℝ) (h : IsIrreducibleLaplacian Q)
    (h' : IsIrreducibleLaplacian
      (Q + d • Matrix.vecMulVec (displacement i j) (displacement i j))) :
    1 + d * dotProduct (displacement i j) ((moorePenrose Q).mulVec (displacement i j)) ≠ 0 := by
  let w := displacement i j
  let T := Q + d • Matrix.vecMulVec w w
  have eq (a : Fin n) : ∑ b, T a b = ∑ b, Q a b := by
    have zero : ∑ b, w b = 0 := by
      simp [w, displacement, Pi.single_apply, Finset.sum_sub_distrib]
    simp only [T,Matrix.add_apply,Finset.sum_add_distrib,Matrix.smul_apply,
      Matrix.vecMulVec_apply,smul_eq_mul, ← Finset.mul_sum, zero, mul_zero, add_zero]
  by_cases sl : IsStrictlyLoopyLaplacian Q
  · obtain ⟨r,hr⟩ := sl.2
    have sl' : IsStrictlyLoopyLaplacian T :=
      ⟨h'.1, r, by rw [eq]; exact hr⟩
    rw [Audit.A3629.moorePenrose_eq_inv Q (unitWhen h sl)]
    exact den Q w d (unitWhen h sl) (unitWhen h' sl')
  · have ll := looplessWhen h sl
    have ll' : IsLooplessLaplacian T := ⟨h'.1,fun i => by rw [eq,ll.2 i]⟩
    obtain ⟨u,e⟩ := Audit.A3629.loopless_shift_inv Q h ll 1 one_ne_zero
    have ut := (Audit.A3629.loopless_shift_inv T h' ll' 1 one_ne_zero).1
    have sw : IsUnit (Q + ((1 : ℝ) / n) • onesMat n + d • Matrix.vecMulVec w w).det := by
      rw [add_right_comm]; exact ut
    have nz := den _ w d u sw
    have vanish : (onesMat n).mulVec w = 0 := Audit.A3629.onesMat_mulVec_single_sub i j
    rw [e, Matrix.add_mulVec, Matrix.smul_mulVec, vanish, smul_zero, add_zero] at nz
    exact nz

private theorem denBlock {n k : ℕ} (h : k ≤ n) (hk : 0 < k) (Q : Matrix (Fin n) (Fin n) ℝ)
    (i j : Fin (n-k)) (d : ℝ) (ha : IsIrreducibleLaplacian Q)
    (ht : IsIrreducibleLaplacian (Q + d • Matrix.vecMulVec
      (displacement (interiorEmbed h i) (interiorEmbed h j))
      (displacement (interiorEmbed h i) (interiorEmbed h j)))) :
    1 + d * dotProduct (displacement i j) ((blockBB h Q)⁻¹.mulVec (displacement i j)) ≠ 0 := by
  let w := displacement (interiorEmbed h i) (interiorEmbed h j)
  let u := displacement i j
  have emb (r s : Fin (n-k)) : interiorEmbed h r = interiorEmbed h s ↔ r = s := by
    simp [interiorEmbed, Fin.ext_iff]
  have uw (r : Fin (n-k)) : w (interiorEmbed h r) = u r := by
    simp [u, w, displacement, Pi.single_apply, emb]
  have sub : blockBB h (Q + d • Matrix.vecMulVec w w) =
      blockBB h Q + d • Matrix.vecMulVec u u := by
    ext r s
    simp only [blockBB, Matrix.submatrix_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.vecMulVec_apply, uw]
  apply den _ _ _ (Audit.A3629.blockBB_det_isUnit h hk Q ha)
  rw [← sub]
  exact Audit.A3629.blockBB_det_isUnit h hk _ ht

private theorem basis {n : ℕ} (i : Fin n) : eVec i = Pi.single i (1 : ℝ) := by
  funext j
  simp [eVec, Pi.single_apply]

private theorem perturb {k n : ℕ} (h : k ≤ n) (d : ℝ) (i j : Fin (n-k)) :
    perturbW h d i j = d • Matrix.vecMulVec
      (displacement (interiorEmbed h i) (interiorEmbed h j))
      (displacement (interiorEmbed h i) (interiorEmbed h j)) := by
  unfold perturbW
  rw [basis, basis]
  rfl

private theorem comp {k n : ℕ} (h : k ≤ n) (Q : Matrix (Fin n) (Fin n) ℝ) :
    accompanying h Q = kronAc h Q := by
  unfold accompanying
  rw [Matrix.neg_mul]
  rfl

private theorem coeff {k : ℕ} (t d : ℝ) (u : Fin k → ℝ) :
    t⁻¹ • (d • outerProd u) = (d / t) • Matrix.vecMulVec u u := by
  rw [smul_smul, mul_comm, ← div_eq_mul_inv]
  rfl

private theorem realSq (a : ℝ) : ‖a‖ ^ 2 = a ^ 2 := by
  rw [Real.norm_eq_abs, sq_abs]

theorem solution : Audit.A3629.claim_14 ↔ Audit.A3629s14.claim_1 := by
  constructor
  · intro H n k h hk kn Q hq _ d i j ne ht _ P Pt hp hpt _ _
    have pos : 0 < n := by omega
    have hp' := Audit.A3629.moorePenrose_eq_of_is (A := Q) (X := P) hp
    have ht' := Audit.A3629.moorePenrose_eq_of_is (A := Q + perturbW h d i j) (X := Pt) hpt
    subst P Pt
    rw [perturb] at ht
    obtain ⟨⟨nn, eqn⟩, pair⟩ := H n k hk kn Q ((asAdj pos Q).mpr hq) i j ne d
      ((asAdj pos _).mpr ht)
    simp only [perturb, basis, comp, coeff, realSq]
    exact ⟨eqn, nn, pair⟩
  · intro H n k hk kn Q irr i j ne d
    dsimp only
    intro ht
    have pos : 0 < n := by omega
    have posk : 0 < k := by omega
    have h := le_of_lt kn
    have fromSecond := H n k h hk kn Q ((asAdj pos Q).mp irr)
      (Audit.A3629.blockBB_det_isUnit h posk Q irr) d i j ne
    simp only [perturb, basis, comp, coeff, realSq] at fromSecond
    obtain ⟨eqn, nn, pair⟩ := fromSecond ((asAdj pos _).mp ht)
      (Audit.A3629.blockBB_det_isUnit h posk _ ht) _ _
      (mpWhen irr) (mpWhen ht) (denBlock h posk Q i j d irr ht)
      (denWhole Q _ _ d irr ht)
    exact ⟨⟨nn,eqn⟩,pair⟩

end Sub.S3629s14
