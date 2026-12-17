import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4248s68

/-- Every edge of `E` is an edge of the complete `r`-partite `r`-graph `K(r, m)`. -/
def IsKrmSubgraph (r m : ℕ) (E : Finset (Finset (Fin r × Fin m))) : Prop :=
  ∀ e ∈ E, e.card = r ∧ e.image Prod.fst = Finset.univ

/-- A hypergraph is simple (linear) if every pair of distinct vertices lies in at most one edge. -/
def IsSimpleHypergraph {V : Type*} [DecidableEq V] (E : Finset (Finset V)) : Prop :=
  ∀ e₁ ∈ E, ∀ e₂ ∈ E, e₁ ≠ e₂ → (e₁ ∩ e₂).card ≤ 1

/-- A hypergraph is `d`-regular if every vertex lies in exactly `d` edges. -/
def IsRegularHypergraph {V : Type*} [DecidableEq V] (E : Finset (Finset V)) (d : ℕ) : Prop :=
  ∀ v : V, (E.filter (fun e => v ∈ e)).card = d

/-- A hypergraph `E` is `ℓ`-list-colourable if every assignment of lists of size `ℓ`
admits a proper colouring (no monochromatic edge). -/
def IsListColourable {V : Type*} (E : Finset (Finset V)) (ℓ : ℕ) : Prop :=
  ∀ L : V → Finset ℕ, (∀ v : V, (L v).card = ℓ) →
    ∃ f : V → ℕ, (∀ v : V, f v ∈ L v) ∧ (∀ e ∈ E, ¬ ∃ c : ℕ, ∀ v ∈ e, f v = c)

/-- The list chromatic number of `E` is at most `B`. -/
def ListChromaticLe {V : Type*} (E : Finset (Finset V)) (B : ℝ) : Prop :=
  ∃ ℓ : ℕ, (ℓ : ℝ) ≤ B ∧ IsListColourable E ℓ

/-- Section 8 of arXiv:1204.6595v3:
For `r ≥ 2` and `m ≥ 1`, there exists an `m`-regular simple subgraph `G` of `K(r, m)`,
giving a simple `m`-regular `r`-graph with list chromatic number at most `2 + log_r m`. -/
def claim_1 : Prop :=
  ∀ r m : ℕ, 2 ≤ r → 1 ≤ m →
    ∃ E : Finset (Finset (Fin r × Fin m)),
      IsKrmSubgraph r m E ∧
      IsSimpleHypergraph E ∧
      IsRegularHypergraph E m ∧
      ListChromaticLe E (2 + Real.log (m : ℝ) / Real.log (r : ℝ))

end Audit.A4248s68
