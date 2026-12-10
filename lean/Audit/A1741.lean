import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.NormNum

set_option autoImplicit false

namespace Audit.A1741

def simpleAdj {n : Nat} (adj : Fin n → Fin n → Bool) : Prop :=
  (∀ u, adj u u = false) ∧ (∀ u v, adj u v = adj v u)

def vertexDegree {n : Nat} (adj : Fin n → Fin n → Bool) (u : Fin n) : Nat :=
  ((List.finRange n).filter (adj u)).length

def monochromaticCopy {n N : Nat} (adj : Fin n → Fin n → Bool)
    (color : Fin N → Fin N → Bool) : Prop :=
  ∃ place : Fin n → Fin N, Function.Injective place ∧
    ∃ hue : Bool, ∀ u v, adj u v = true → color (place u) (place v) = hue

def claim_1 : Prop :=
  ∃ c : ℝ, ∀ (n delta N : Nat) (adj : Fin n → Fin n → Bool),
    simpleAdj adj → (∀ u, vertexDegree adj u ≤ delta) → (∃ u, vertexDegree adj u = delta) →
    (2 : ℝ)^(c*(delta : ℝ)*Real.logb 2 delta)*(n : ℝ) ≤ (N : ℝ) →
    ∀ color : Fin N → Fin N → Bool, (∀ u v, color u v = color v u) →
      monochromaticCopy adj color

end Audit.A1741
