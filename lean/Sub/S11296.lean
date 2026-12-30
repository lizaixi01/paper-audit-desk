import Audit.A10903
import Audit.A10903s15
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
namespace Sub.S11296

open Audit.A10903 Real
open scoped Classical
variable {m n : ℕ}

private def good (t : ℝ) (k : ℕ) (E : Obs m n) : Prop :=
  ∀ (x : GridV m) (y : GridV n),
    (∑ e ∈ E, x e.1*y e.2) ≤
      t*density m n k/(n*√(asp m n))*lOne x*lOne y +
      t*√(asp m n*density m n k)*√(vSq x)*√(vSq y)

private lemma fixed_card (t : ℝ) (m n k : ℕ) :
    pFixed m n k (good t k) = pFixed m n k (fun E => graphControl E t) := by
  have h : ((Finset.univ : Obs m n).powersetCard k).filter (good t k) =
      ((Finset.univ : Obs m n).powersetCard k).filter (fun E => graphControl E t) := by
    apply Finset.filter_congr
    intro E hE
    rw [← (Finset.mem_powersetCard.mp hE).2]
    rfl
  simp only [pFixed, h]

private lemma no_edges (t : ℝ) (m n : ℕ) (hn : 0 < n) :
    1 - 1/(n:ℝ)^5 < pFixed m n 0 (good t 0) := by
  have e : good t 0 (∅ : Obs m n) := by simp [good,density]
  have a : 0 < 1 / (n:ℝ)^5 := by positivity
  have all : ({∅} : Finset (Obs m n)).filter (good t 0) = {∅} :=
    Finset.filter_true_of_mem (by simpa using e)
  rw [pFixed]
  simp only [Finset.powersetCard_zero,all,Finset.card_singleton,Nat.cast_one,div_one]
  exact sub_lt_self (1:ℝ) a

theorem solution : Audit.A10903.claim_15 ↔ Audit.A10903s15.claim_1 := by
  constructor
  · rintro ⟨c,t,hc,ht,h⟩
    refine ⟨c,t,hc,ht,?_⟩
    intro m n k hn nm kmn
    dsimp only
    intro hε
    change 1 - 1/(n:ℝ)^5 < pFixed m n k (good t k)
    rcases Nat.eq_zero_or_pos k with rfl|hk
    · exact no_edges t m n hn
    rw [fixed_card]
    exact h m n k ⟨hn,nm⟩ hk kmn hε
  · rintro ⟨c,t,hc,ht,h⟩
    refine ⟨c,t,hc,ht,?_⟩
    rintro m n k ⟨hn,nm⟩ _ kmn hε
    rw [← fixed_card]
    exact h m n k hn nm kmn hε

end Sub.S11296
