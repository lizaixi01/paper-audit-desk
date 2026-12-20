import Mathlib.Basic.Real.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Basic

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A5509s73

-- Conclusion (2), threshold order assertion only. Use the
-- branch characterization of Proposition 3.2 on the full real line.
abbrev UnitVal := Set.Icc (0 : ℝ) 1
abbrev BranchPair := (ℝ → UnitVal) × (ℝ → UnitVal)

def upperSemi (f : ℝ → UnitVal) : Prop :=
  ∀ x b : ℝ, (f x).val < b → ∃ δ : ℝ, 0 < δ ∧
    ∀ y : ℝ, x - δ < y → y < x + δ → (f y).val < b

def fuzzy (u : BranchPair) : Prop :=
  upperSemi u.1 ∧ upperSemi u.2 ∧ Monotone u.1 ∧ Antitone u.2 ∧
  (∃ x, (u.1 x).val = 0) ∧ (∃ y, (u.2 y).val = 0) ∧
  (∀ x, max (u.1 x).val (u.2 x).val = 1)

-- Residuation on the complete unit interval expresses left continuity.
def residuated (T R : UnitVal → UnitVal → UnitVal) : Prop :=
  (∀ a b, T a b = T b a) ∧ (∀ a b c, T (T a b) c = T a (T b c)) ∧
  (∀ a, T a ⟨1, zero_le_one, le_rfl⟩ = a) ∧
  (∀ a, Monotone (T a)) ∧ (∀ a b c, T a b ≤ c ↔ b ≤ R a c)

-- α ≤ inf P_x iff it is a lower bound at every x.
def threshold (R : UnitVal → UnitVal → UnitVal) (α : UnitVal) (u v : BranchPair) : Prop :=
  ∀ x, α ≤ R (v.1 x) (u.1 x) ∧ α ≤ R (u.2 x) (v.2 x)

def claim_1 : Prop :=
  ∀ T R, residuated T R → ∀ α : UnitVal,
  let r := threshold R α
  (∀ u, fuzzy u → r u u) ∧
  (∀ u v, fuzzy u → fuzzy v → r u v → r v u → u = v) ∧
  (∀ u v w, fuzzy u → fuzzy v → fuzzy w → r u v → r v w → r u w)

end Audit.A5509s73
