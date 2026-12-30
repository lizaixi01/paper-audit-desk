import Audit.A10903
import Audit.A10903s17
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
namespace Sub.S11297

open Audit.A10903 Audit.A10903s17 Matrix Real WithLp
open scoped Classical Matrix.Norms.L2Operator

variable {m n r : ℕ}

private lemma norm_grid (x : GridV r) :
    ‖(toLp 2 x : EuclideanSpace ℝ (Fin r))‖ = √(vSq x) := by
  rw [EuclideanSpace.norm_eq]
  simp [vSq,Real.norm_eq_abs]

private lemma pair_bound (A : RMat m r) (S : RMat r r) (B : RMat n r) (i : Fin m) (j : Fin n) :
    ((A * S * Bᵀ) i j)^2 ≤ ‖S‖ ^ 2 * (√(vSq (A i)) * √(vSq (B j)))^2 := by
  let x : EuclideanSpace ℝ (Fin r) := toLp 2 (A i)
  let y : EuclideanSpace ℝ (Fin r) := toLp 2 (B j)
  let z : EuclideanSpace ℝ (Fin r) := toLp 2 (S *ᵥ (B j))
  have d : ‖z‖ ≤ ‖S‖ * ‖y‖ := Matrix.l2_opNorm_mulVec S y
  have e : (A * S * Bᵀ) i j = inner ℝ z x := by
    rw [Matrix.mul_assoc,Matrix.mul_apply]
    simp [x,z,PiLp.inner_apply,Matrix.mulVec,dotProduct,Matrix.mul_apply]
  rw [e,← norm_grid,← norm_grid,← mul_pow]
  change (inner ℝ z x)^2 ≤ (‖S‖ * (‖x‖ * ‖y‖))^2
  rw [← sq_abs]
  apply pow_le_pow_left₀ (abs_nonneg _)
  calc
    _ ≤ ‖z‖*‖x‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖S‖*‖y‖*‖x‖ := mul_le_mul_of_nonneg_right d (norm_nonneg _)
    _ = _ := by ring


private noncomputable def rowLen (A : RMat m r) : RMat m 1 :=
  fun i _ => √(vSq (A i))

private lemma rowLen_sq (A : RMat m r) (i : Fin m) :
    vSq (rowLen A i) = vSq (A i) := by
  have nn : 0 ≤ vSq (A i) := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  simpa [vSq,rowLen] using Real.sq_sqrt nn

private lemma rowLen_sq_sum (A : RMat m r) : fSq (rowLen A) = fSq A := by
  simp only [fSq,rowLen_sq]

private lemma rowLen_prod (A : RMat m r) (B : RMat n r) (i : Fin m) (j : Fin n) :
    (rowLen A * (1 : RMat 1 1) * (rowLen B)ᵀ) i j = √(vSq (A i))*√(vSq (B j)) := by
  rw [Matrix.mul_one]
  simp [Matrix.mul_apply,rowLen]

private lemma rowLen_cap {μ : ℝ} {A : RMat m r} (ha : rowBound73 μ A) :
    tube (rowLen A) (μ*r) := by
  intro i
  rw [rowLen_sq,Nat.cast_one,mul_one]
  exact ha i

private lemma collapse {μ : ℝ} {A : RMat m r} (ha : rowBound73 μ A) (le : μ*r ≤ 0) :
    A = 0 := by
  ext i j
  have s : (A i j)^2 ≤ vSq (A i) :=
    Finset.single_le_sum (f := fun a => (A i a)^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
  have e : (A i j)^2 ≤ 0 := (s.trans (ha i)).trans le
  rw [Matrix.zero_apply]
  nlinarith

private lemma expand73 (α ε C q b d N : ℝ) (ha : 0 ≤ α) (he : 0 < ε) :
    C * q^2 * (√α*N*ε) * d * (d + b*√α / √ε) =
      C * q^2 * √α * N * ε * d^2 + C * q^2 * α * b * N * √ε * d := by
  have hp := Real.sqrt_pos.2 he
  field_simp
  have he' := Real.sq_sqrt he.le
  have ha' := Real.sq_sqrt ha
  ring_nf
  rw [he',ha']
  ring


private lemma event_iff (E : Obs m n) (C : ℝ) (hn : 0 < n)
    (he : 0 < density m n E.card) :
    edgeEnergy E C ↔ goodSample73 C (asp m n) (density m n E.card) E := by
  have ha : 0 ≤ asp m n := by unfold asp; positivity
  let ε := density m n E.card
  let α := asp m n
  constructor
  · intro left r μ X Y S hx hy
    let d := fSq X/m + fSq Y/n
    change _ ≤ C * ‖S‖ ^ 2 * √α * n * ε * d ^ 2 +
      C * ‖S‖ ^ 2 * α * μ * r * n * √ε * d
    rcases le_or_gt (μ * r) 0 with le|gt
    · have hnul := collapse hx le
      have hnul' := collapse hy le
      have hdz : d = 0 := by simp [d, hnul, hnul', fSq, vSq]
      simp [hdz, hnul]
    have rone := left 1 (μ*r) (rowLen X) (rowLen Y) (1 : RMat 1 1)
      (by decide) hn gt (rowLen_cap hx) (rowLen_cap hy)
    simp only [rowLen_prod,rowLen_sq_sum,op,norm_one,Nat.cast_one,one_pow,mul_one] at rone
    calc
      _ ≤ ∑ e ∈ E, ‖S‖^2 * (√(vSq (X e.1))*√(vSq (Y e.2)))^2 :=
        Finset.sum_le_sum fun e _ => pair_bound X S Y e.1 e.2
      _ = ‖S‖^2 * ∑ e ∈ E, (√(vSq (X e.1))*√(vSq (Y e.2)))^2 := (Finset.mul_sum ..).symm
      _ ≤ ‖S‖^2 * (C * (√α*n*ε) * d * (d + μ*r*√α / √ε)) :=
        mul_le_mul_of_nonneg_left rone (sq_nonneg _)
      _ = C * ‖S‖^2 * (√α*n*ε) * d * (d + μ*r*√α / √ε) := by ring
      _ = _ := by rw [expand73 α ε C ‖S‖ (μ*r) d n ha he]; ring
  · intro right r μ X Y S _ _ _ hx hy
    have e := right r μ X Y S hx hy
    dsimp only at e ⊢
    rw [expand73 _ _ _ _ (μ*r) _ _ ha he,← mul_assoc _ μ]
    exact e


private lemma fixed_card (t : ℝ) (m n k : ℕ) (hn : 0 < n) (nm : n ≤ m) (hk : 0 < k) :
    pFixed m n k (goodSample73 t (asp m n) (density m n k)) =
      pFixed m n k (fun E => edgeEnergy E t) := by
  have h : ((Finset.univ : Obs m n).powersetCard k).filter
      (goodSample73 t (asp m n) (density m n k)) =
      ((Finset.univ : Obs m n).powersetCard k).filter (fun E => edgeEnergy E t) := by
    apply Finset.filter_congr
    intro E hE
    rw [← (Finset.mem_powersetCard.mp hE).2]
    have hm := hn.trans_le nm
    have hk' : 0 < E.card := by rw [(Finset.mem_powersetCard.mp hE).2]; exact hk
    exact (event_iff E t hn (by unfold density; positivity)).symm
  simp only [pFixed, h]

private lemma no_edges (t : ℝ) (m n : ℕ) (hn : 0 < n) :
    1 - 1/(n:ℝ)^5 < pFixed m n 0 (goodSample73 t (asp m n) (density m n 0)) := by
  have e : goodSample73 t (asp m n) (density m n 0) (∅ : Obs m n) := by
    intro r μ X Y S _ _
    simp [density]
  have a : 0 < 1 / (n:ℝ)^5 := by positivity
  have all : ({∅} : Finset (Obs m n)).filter
      (goodSample73 t (asp m n) (density m n 0)) = {∅} :=
    Finset.filter_true_of_mem (by simpa using e)
  rw [pFixed]
  simp only [Finset.powersetCard_zero,all,Finset.card_singleton,Nat.cast_one,div_one]
  exact sub_lt_self (1:ℝ) a

theorem solution : Audit.A10903.claim_17 ↔ Audit.A10903s17.claim_1 := by
  constructor
  · rintro ⟨c,t,hc,ht,h⟩
    refine ⟨c,t,hc,ht,?_⟩
    intro m n k hn nm kmn
    dsimp only
    intro hε
    change 1 - 1/(n:ℝ)^5 < pFixed m n k (goodSample73 t (asp m n) (density m n k))
    rcases Nat.eq_zero_or_pos k with rfl|hk
    · exact no_edges t m n hn
    rw [fixed_card _ _ _ _ hn nm hk]
    exact h m n k ⟨hn,nm⟩ hk kmn hε
  · rintro ⟨c,t,hc,ht,h⟩
    refine ⟨c,t,hc,ht,?_⟩
    rintro m n k ⟨hn,nm⟩ hk kmn hε
    rw [← fixed_card _ _ _ _ hn nm hk]
    exact h m n k hn nm kmn hε

end Sub.S11297
