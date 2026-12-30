import Audit.A10903
import Audit.A10903s18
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
namespace Sub.S11298

open Audit.A10903 Audit.A10903s18 Matrix Real

variable {m n r : ℕ}

private noncomputable def velocity (g : Arc n r) := g.L * diagonal g.θ * g.Rᵀ

private lemma active_normal (g : Arc n r) (hr : g.Rᵀ * g.R = 1) :
    (velocity g)ᵀ * g.U = 0 ↔ ∀ j, g.θ j ≠ 0 → ∀ i, (g.Uᵀ * g.L) i j = 0 := by
  have turn : (velocity g)ᵀ * g.U = 0 ↔ g.Uᵀ * (velocity g) = 0 := by
    constructor <;> intro h <;> simpa using congrArg Matrix.transpose h
  rw [turn]
  have elim : g.Uᵀ * (velocity g) = 0 ↔ (g.Uᵀ * g.L) * diagonal g.θ = 0 := by
    unfold velocity
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc]
    constructor
    · intro h
      simpa only [Matrix.mul_assoc _ g.Rᵀ g.R, hr, Matrix.mul_one, Matrix.zero_mul]
        using congrArg (fun B : RMat r r => B * g.R) h
    · intro h
      rw [h, Matrix.zero_mul]
  rw [elim]
  constructor
  · intro h j hj i
    have hx := congrFun (congrFun h i) j
    simp only [Matrix.mul_diagonal,Matrix.zero_apply] at hx
    exact (mul_eq_zero.mp hx).resolve_right hj
  · intro h
    ext i j
    rw [Matrix.mul_diagonal,Matrix.zero_apply]
    by_cases e : g.θ j = 0
    · rw [e,mul_zero]
    rw [h j e i,zero_mul]

private lemma endpointSum (g : Arc n r) :
    g.X 1 = g.U * g.R * Matrix.diagonal (fun k => cos (g.θ k)) * g.Rᵀ +
      g.L * Matrix.diagonal (fun k => sin (g.θ k)) * g.Rᵀ := by
  simp only [Arc.X,Arc.mix,Arc.axes,Arc.A,mul_one,Matrix.add_mul]


private lemma endSpeed (g : Arc n r) :
    g.H = -(g.U * g.R * diagonal (fun k => g.θ k * sin (g.θ k)) * g.Rᵀ) +
      g.L * diagonal (fun k => g.θ k * cos (g.θ k)) * g.Rᵀ := by
  have h : diagonal (fun k => -g.θ k * sin (g.θ k)) =
      -diagonal (fun k => g.θ k * sin (g.θ k)) := by
    ext i j
    by_cases e : i=j <;> simp [e]
  simp only [Arc.H,Arc.mix,Arc.axes,Arc.A,h,Matrix.add_mul,Matrix.mul_neg,Matrix.neg_mul]

private lemma forward {g : Arc n r} (h : g.valid) :
    geodesicData81 g.U (velocity g) (g.X 1) g.H := by
  obtain ⟨_,_,_,hu,hl,hr,ha,hh⟩ := h
  refine ⟨hu,(active_normal g hr.1).mpr hh, g.L,g.R,g.θ,hl,hr.1,?_,rfl,endpointSum g,endSpeed g⟩
  intro j
  rw [abs_of_nonneg (ha j).1]
  exact (ha j).2

private lemma rank_frame {U : RMat n r} (hn : 0 < n) (h : frame U) : r ≤ n := by
  have e : ((n:ℝ)⁻¹ • Uᵀ) * U = 1 := by
    rw [Matrix.smul_mul, h,smul_smul,inv_mul_cancel₀ (by positivity),one_smul]
  have k := (Matrix.rank_mul_le_right ((n:ℝ)⁻¹ • Uᵀ) U).trans (Matrix.rank_le_card_height U)
  simpa [e] using k

private noncomputable def turn (L : RMat n r) (θ : GridV r) : RMat n r :=
  fun i j => if θ j < 0 then -L i j else L i j

private lemma turn_frame {L : RMat n r} (h : frame L) (θ : GridV r) :
    frame (turn L θ) := by
  unfold frame at h ⊢
  ext i j
  have hij := congrFun (congrFun h i) j
  by_cases e : i=j
  · subst j
    by_cases l : θ i < 0 <;> simpa [Matrix.mul_apply, turn,l] using hij
  simp [Matrix.mul_apply,  e] at hij
  by_cases l : θ i < 0 <;> by_cases k : θ j < 0 <;>
    simp [Matrix.mul_apply, turn,l,k,e,hij,Finset.sum_neg_distrib]


private lemma fromEndpoint {U W X H : RMat n r} (hn : 0 < n) (rp : 0 < r)
    (e : geodesicData81 U W X H) :
    ∃ g : Arc n r, g.valid ∧ g.U = U ∧ g.X 1 = X ∧ g.H = H := by
  obtain ⟨hu,hw,L,R,θ,hL,hR,hθ,hW,hX,hH⟩ := e
  let g : Arc n r := ⟨U,turn L θ,R,fun k => |θ k|⟩
  have vv : turn L θ * diagonal (fun k => |θ k|) = L * diagonal θ := by
    ext i j
    rcases lt_or_ge (θ j) 0 with l|l
    · simp [turn,l,abs_of_neg l]
    simp [turn,not_lt.mpr l,abs_of_nonneg l]
  have v : velocity g = W := by
    change turn L θ * diagonal (fun k => |θ k|) * Rᵀ = W
    rw [vv,hW]
  have valid : g.valid := by
    refine ⟨hn,rp,rank_frame hn hu,hu,turn_frame hL θ,⟨hR,mul_eq_one_comm.mp hR⟩,
      fun j => ⟨abs_nonneg _,hθ j⟩,(active_normal g hR).mp ?_⟩
    rw [v]
    exact hw
  have vs : turn L θ * diagonal (fun k => sin |θ k|) =
      L * diagonal (fun k => sin (θ k)) := by
    ext i j
    rcases lt_or_ge (θ j) 0 with l|l
    · simp [turn,l,abs_of_neg l]
    simp [turn,not_lt.mpr l,abs_of_nonneg l]
  have vc : turn L θ * diagonal (fun k => |θ k| * cos |θ k|) =
      L * diagonal (fun k => θ k * cos (θ k)) := by
    ext i j
    rcases lt_or_ge (θ j) 0 with l|l
    · simp [turn,l,abs_of_neg l]
    simp [turn,not_lt.mpr l,abs_of_nonneg l]
  have ab : (fun k => |θ k| * sin |θ k|) = fun k => θ k * sin (θ k) := by
    funext k
    rcases lt_or_ge (θ k) 0 with l|l
    · simp [abs_of_neg l]
    simp [abs_of_nonneg l]
  refine ⟨g,valid,rfl,?_,?_⟩
  · rw [endpointSum,hX]
    dsimp only [g]
    simp only [vs,Real.cos_abs]
  rw [endSpeed,hH]
  dsimp only [g]
  rw [ab,vc]
private lemma rowPos {A : RMat n r} (nr : 0 < n) (rp : 0 < r)
    (h : frame A) {μ : ℝ} (cap : tube A μ) : 0 < μ := by
  by_contra! hμ
  let j : Fin r := ⟨0,rp⟩
  have vanish (i : Fin n) : A i j = 0 := by
    have sl : (A i j)^2 ≤ vSq (A i) :=
      Finset.single_le_sum (f := fun a => (A i a)^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
    have e : (A i j)^2 ≤ 0 := sl.trans ((cap i).trans (mul_nonpos_of_nonpos_of_nonneg hμ (by positivity)))
    nlinarith
  have gram := congrFun (congrFun h j) j
  simp [Matrix.mul_apply,vanish] at gram
  exact (show (0:ℝ) < n by positivity).ne gram



private lemma oneSide (arc : Audit.A10903.claim_18) {μ : ℝ} {U W X H : RMat n r}
    (hn : 0 < n) (rp : 0 < r) (e : geodesicData81 U W X H)
    (hu : tube U μ) (hx : tube X (4*μ)) : tube H ((11/2)*π^2*μ) := by
  obtain ⟨g,hg,rfl,rfl,rfl⟩ := fromEndpoint hn rp e
  have hμ := rowPos hn rp hg.2.2.2.1 hu
  exact (arc n n r g g μ le_rfl hg hg hμ hu hu hx hx).1

theorem solution : Audit.A10903.claim_18 ↔ Audit.A10903s18.claim_1 := by
  constructor
  · intro arc m n r μ U W X H V Z Y K hm hn hr first second h₀ h₁
    exact ⟨oneSide arc (μ := μ) hm hr first h₀.1 h₁.1,
           oneSide arc (μ := μ) hn hr second h₀.2 h₁.2⟩
  · intro pt m n r g f μ _ hg hf _ ug uf xg xf
    exact pt m n r μ g.U (velocity g) (g.X 1) g.H f.U (velocity f) (f.X 1) f.H
      hg.1 hf.1 hg.2.1 (forward hg) (forward hf) ⟨ug,uf⟩ ⟨xg,xf⟩

end Sub.S11298
