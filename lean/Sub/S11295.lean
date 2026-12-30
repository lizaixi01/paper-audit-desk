import Audit.A10903
import Audit.A10903s16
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
namespace Sub.S11295

open Audit.A10903 Audit.A10903s16 Matrix Real

variable {m n r : ℕ}

private lemma active_normal (g : Arc n r) (hr : g.Rᵀ * g.R = 1) :
    g.Wᵀ * g.U = 0 ↔ ∀ j, g.θ j ≠ 0 → ∀ i, (g.Uᵀ * g.L) i j = 0 := by
  have turn : g.Wᵀ * g.U = 0 ↔ g.Uᵀ * g.W = 0 := by
    constructor <;> intro h <;> simpa using congrArg Matrix.transpose h
  rw [turn]
  have elim : g.Uᵀ * g.W = 0 ↔ (g.Uᵀ * g.L) * diagonal g.θ = 0 := by
    unfold Arc.W makeM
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

private lemma toEndpoint {g : Arc n r} (h : g.valid) : grassEndpoint g.U g.W (g.X 1) := by
  obtain ⟨_,_,_,hu,hl,hr,ha,hh⟩ := h
  exact ⟨hu,(active_normal g hr.1).mpr hh, g.L,g.R,g.θ,hl,hr.1,ha,rfl,endpointSum g⟩

private lemma fromEndpoint {U W X : RMat n r} (rp : 0 < r) (rd : r ≤ n)
    (e : grassEndpoint U W X) : ∃ g : Arc n r, g.valid ∧ g.U = U ∧ g.W = W ∧ g.X 1 = X := by
  obtain ⟨hu,hw,L,R,θ,hL,hR,hθ,rfl,rfl⟩ := e
  let g : Arc n r := ⟨U,L,R,θ⟩
  exact ⟨g, ⟨rp.trans_le rd,rp,rd,hu,hL,⟨hR,mul_eq_one_comm.mp hR⟩,hθ,
    (active_normal g hR).mp hw⟩, rfl,rfl,endpointSum g⟩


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

theorem solution : Audit.A10903.claim_16 ↔ Audit.A10903s16.claim_1 := by
  constructor
  · intro arc m n r rp rd nm μ U W X V Z Y first second init fin
    obtain ⟨g,hg,rfl,rfl,rfl⟩ := fromEndpoint rp (rd.trans nm) first
    obtain ⟨f,hf,rfl,rfl,rfl⟩ := fromEndpoint rp rd second
    have hμ := rowPos (rp.trans_le rd) rp hf.2.2.2.1 (μ := μ) init.2
    exact arc m n r g f μ nm hg hf hμ init.1 init.2 fin.1 fin.2
  · intro pt m n r g f μ nm hg hf _ ug uf xg xf
    exact pt m n r hf.2.1 hf.2.2.1 nm μ g.U g.W (g.X 1) f.U f.W (f.X 1)
      (toEndpoint hg) (toEndpoint hf) ⟨ug,uf⟩ ⟨xg,xf⟩

end Sub.S11295
