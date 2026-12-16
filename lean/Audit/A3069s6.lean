import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3069s6

/-- Diameter of a set with respect to a (pseudo)metric `d`. -/
noncomputable def pdiam {X : Type*} (d : X → X → ℝ) (E : Set X) : ℝ :=
  sSup {r | ∃ x ∈ E, ∃ y ∈ E, d x y = r}

/-- The paper's ε-covering number: the minimum n ≥ 1 such that there exists
an open cover `{U_1,…,U_n}` with diameter `< ε`. -/
noncomputable def CovNum {X : Type*} [TopologicalSpace X] (d : X → X → ℝ) (ε : ℝ) : ℕ :=
  sInf {n : ℕ | 1 ≤ n ∧ ∃ U : Fin n → Set X,
    (∀ i, IsOpen (U i)) ∧ (∀ i, pdiam d (U i) < ε) ∧ ⋃ i, U i = ⊤}

/-- A metric on `X` compatible with the given topology: distance axioms and
the balls form a neighborhood basis. -/
def IsCompatibleMetric {X : Type*} [TopologicalSpace X] (d : X → X → ℝ) : Prop :=
  (∀ x, d x x = 0) ∧ (∀ x y, d x y = 0 → x = y) ∧
  (∀ x y, d x y = d y x) ∧
  (∀ x y z, d x z ≤ d x y + d y z) ∧
  (∀ x, ∀ r > 0, {y | d x y < r} ∈ nhds x) ∧
  (∀ x, ∀ U ∈ nhds x, ∃ r > 0, {y | d x y < r} ⊆ U)

/-- Tame growth of covering numbers: for every δ > 0,
lim_{ε→0} ε^δ · log #(X,d,ε) = 0  (logarithm in base two). -/
def TameGrowth {X : Type*} [TopologicalSpace X] (d : X → X → ℝ) : Prop :=
  ∀ δ > 0,
    Filter.Tendsto (fun ε : ℝ => ε ^ δ *
      (Real.log ((CovNum d ε : ℝ)) / Real.log 2))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)

def claim_1 : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [CompactSpace X],
    ∀ d : X → X → ℝ, IsCompatibleMetric d →
      ∃ d' : X → X → ℝ,
        IsCompatibleMetric d' ∧
        (∀ x y : X, d' x y ≤ d x y) ∧
        TameGrowth d'

end Audit.A3069s6
