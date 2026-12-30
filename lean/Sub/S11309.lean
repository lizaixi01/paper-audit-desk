import Audit.A10232
import Audit.A10232s26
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
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Topology.Instances.Matrix
import Mathlib.Data.Finset.Powerset
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.Basic
import Mathlib.LinearAlgebra.Matrix.Diagonal
import Mathlib.Probability.Independence.Integration

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S11309

open Audit.A10232 Audit.A10232s26

private lemma same_order {p : ℕ} {R s : ℝ} {x : V p}
    (hR : 0 < R) (hs : 0 < s) (hs1 : s ≤ 1) :
    decays x R s ↔ obeys_decay p R s x := by
  constructor
  · rintro ⟨_, _, _, e, h, he⟩
    refine ⟨e, fun _ _ hij => h hij, fun i => ?_⟩
    simpa only [Nat.cast_add,Nat.cast_one,neg_div] using he i
  · rintro ⟨e, h, he⟩
    refine ⟨hR, hs, hs1, e, fun {_ _} hij => h _ _ hij, fun i => ?_⟩
    simpa only [Nat.cast_add,Nat.cast_one,neg_div] using he i

theorem solution : Audit.A10232.claim_26 ↔ Audit.A10232s26.claim_1 := by
  constructor
  · intro hh p R s σ x _ hR hs hs1 hσ hd
    exact hh x R σ s ((same_order hR hs hs1).mpr hd) hσ
  · intro hh p x R σ s hd hσ
    have hr := hd.1
    have hs := hd.2.1
    have hh1 := hd.2.2.1
    rcases Nat.eq_zero_or_pos p with e | hp
    · subst p
      simpa [high] using Real.rpow_nonneg (div_nonneg hr.le hσ.le) (1/s)
    · exact hh p R s σ x hp hr hs hh1 hσ ((same_order hr hs hh1).mp hd)

end Sub.S11309
