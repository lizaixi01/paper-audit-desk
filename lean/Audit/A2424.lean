import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Maps

set_option autoImplicit false

namespace Audit.A2424

open scoped BigOperators

noncomputable def countCliques {V : Type} [Fintype V] (G : SimpleGraph V) (t : ℕ) : ℕ := by
  classical
  exact (G.cliqueFinset t).card

noncomputable def countIndependent {V : Type} [Fintype V] (G : SimpleGraph V) (t : ℕ) : ℕ := by
  classical
  exact (G.indepSetFinset t).card

noncomputable def vertexDegree {V : Type} [Fintype V] (G : SimpleGraph V) (v : V) : ℕ := by
  classical
  exact G.degree v

noncomputable def countEdges {V : Type} [Fintype V] (G : SimpleGraph V) : ℕ := by
  classical
  exact G.edgeFinset.card

def cliqueWith {a b : ℕ} (H : SimpleGraph (Fin b)) : SimpleGraph (Fin a ⊕ Fin b) where
  Adj u v := match u, v with
    | .inl i, .inl j => i ≠ j
    | .inr i, .inr j => H.Adj i j
    | _, _ => False
  symm := by
    constructor
    intro u v h
    cases u <;> cases v
    · exact Ne.symm h
    · exact h
    · exact h
    · exact H.adj_symm h
  loopless := by
    constructor
    intro u h
    cases u
    · exact h rfl
    · exact H.loopless.irrefl _ h

def cliqueExtremal (t : ℕ) : Prop :=
  ∀ (d b : ℕ), 1 ≤ b → b ≤ d + 1 →
    ∀ G : SimpleGraph (Fin (d + 1 + b)),
      (∀ v, vertexDegree G v ≤ d) →
      let K : SimpleGraph (Fin (d + 1) ⊕ Fin b) := cliqueWith ⊤
      countCliques G t ≤ countCliques K t ∧
      (t ≤ b → countCliques G t = countCliques K t → Nonempty (G ≃g K)) ∧
      (b < t → t ≤ d + 1 →
        (countCliques G t = countCliques K t ↔
          ∃ H : SimpleGraph (Fin b), Nonempty (G ≃g (cliqueWith (a := d + 1) H))))

noncomputable def realChoose (x : ℝ) (k : ℕ) : ℝ :=
  (∏ i ∈ Finset.range k, (x - (i : ℝ))) / (k.factorial : ℝ)

noncomputable def u (x : ℝ) : ℝ := (1 + Real.sqrt (1 + 8 * x)) / 2

noncomputable def f (t : ℕ) (x : ℝ) : ℝ :=
  if u x < (t : ℝ) - 2 then 0 else realChoose (u x) (t - 1)

noncomputable def printedDerivative (t : ℕ) (x : ℝ) : ℝ :=
  (2 / Real.sqrt (1 + 8 * x)) *
    ∑ j ∈ Finset.range (t - 1), ∏ i ∈ (Finset.range (t - 1)).erase j, (u x - (i : ℝ))

-- Retain the two audited proof steps under their previous numbers.
def claim_1 : Prop :=
  ∀ (b d : ℕ), 1 ≤ b → b ≤ d →
    let n := d + 1 + b
    let lhs := ((n.choose 3 : ℕ) : ℝ) - (n : ℝ) * (b : ℝ) * (d : ℝ) / 2
    let rhs := (((d + 1).choose 3 : ℕ) : ℝ) + ((b.choose 3 : ℕ) : ℝ)
    lhs = rhs - (b : ℝ) * ((d : ℝ) + 1 - (b : ℝ)) / 2 ∧ lhs < rhs

def claim_2 : Prop :=
  ∀ (t : ℕ) (x : ℝ), 4 ≤ t → realChoose ((t : ℝ) - 2) 2 < x →
    deriv (f t) x = printedDerivative t x

def claim_3 : Prop :=
  ∀ (n d t : ℕ), d ≤ n / 2 → 3 ≤ t → ∀ G : SimpleGraph (Fin n),
    (∀ v, d ≤ vertexDegree G v) →
    let K := completeBipartiteGraph (Fin d) (Fin (n - d))
    countIndependent G t ≤ countIndependent K t ∧
    (t ≤ d → countIndependent G t = countIndependent K t → Nonempty (G ≃g K))

def claim_4 : Prop := ∀ t : ℕ, 3 ≤ t → cliqueExtremal t

def claim_5 : Prop := cliqueExtremal 3

def claim_6 : Prop :=
  ∀ (k : ℕ) (x : ℝ), 3 ≤ k → (k : ℝ) ≤ x → ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
    (countEdges G : ℝ) = realChoose x 2 → (countCliques G k : ℝ) ≤ realChoose x k

def claim_7 : Prop := cliqueExtremal 3 → ∀ t : ℕ, 3 < t → cliqueExtremal t

end Audit.A2424
