import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Range
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Instances.Real.Lemmas

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4784s3

open Filter
open scoped Topology Classical

/-- Vertices are numbered from zero. Each possible edge is listed once. -/
def edgeSpace (m : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range m).product (Finset.range m)).filter (fun e => e.1 < e.2)

abbrev GraphEdges := Finset (ℕ × ℕ)

/-- Floor cn. The binomial law is used as n tends to infinity, so d/n ≤ 1
    from n = 6 onwards. -/
def vertexCount (n : ℕ) : ℕ := 729 * n / 100

noncomputable def edgeProb (n : ℕ) : ℝ := 514 / 100 / (n : ℝ)

noncomputable def mass (n : ℕ) (G : GraphEdges) : ℝ :=
  edgeProb n ^ G.card *
    (1 - edgeProb n) ^ ((edgeSpace (vertexCount n)).card - G.card)

noncomputable def eventProb (n : ℕ) (A : GraphEdges → Prop) : ℝ :=
  ∑ G ∈ (edgeSpace (vertexCount n)).powerset, if A G then mass n G else 0

/-- The paper suppresses rounding. Use the least integer at least αn,
    with α = (7.29 - 3)/4. -/
def cutSize (n : ℕ) : ℕ := (429 * n + 399) / 400

def joins (G : GraphEdges) (S T : Finset ℕ) : Prop :=
  ∃ i ∈ S, ∃ j ∈ T, (min i j, max i j) ∈ G

def allCuts (n : ℕ) (G : GraphEdges) : Prop :=
  ∀ S T : Finset ℕ, S ⊆ Finset.range (vertexCount n) →
    T ⊆ Finset.range (vertexCount n) → Disjoint S T →
    S.card = cutSize n → T.card = cutSize n → joins G S T

/-- Lemma 2.2. The relative error can be made smaller than any fixed
    positive tolerance jointly with the strict edge bound and all cuts. -/
def claim_1 : Prop :=
  ∀ ε : ℝ, 0 < ε →
    Tendsto (fun n : ℕ => eventProb n (fun G =>
      |(G.card : ℝ) / ((n : ℝ) * (729 / 100 : ℝ)^2 * (514 / 100) / 2) - 1| < ε ∧
      G.card < 137 * n ∧ allCuts n G)) atTop (𝓝 1)

end Audit.A4784s3
