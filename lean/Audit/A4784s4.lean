import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Range
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Instances.Real.Lemmas

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4784s4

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

/-- Extending the colouring to missing edges has no effect. A copy of
    P_n uses n distinct vertices, with no induced-subgraph condition. -/
def arrowsPath (m n : ℕ) (G : GraphEdges) : Prop :=
  ∀ color : (ℕ × ℕ) → Bool,
    ∃ (v : Fin n → Fin m) (b : Bool), Function.Injective v ∧
      ∀ i j : Fin n, j.val = i.val + 1 →
        let e := (min (v i).val (v j).val, max (v i).val (v j).val)
        e ∈ G ∧ color e = b

/-- Random graph assertion in the proof of Theorem 1.1. -/
def claim_1 : Prop :=
  Tendsto (fun n : ℕ => eventProb n (arrowsPath (vertexCount n) n)) atTop (𝓝 1)

end Audit.A4784s4
