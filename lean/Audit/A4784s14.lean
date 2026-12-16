import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Range
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4784s14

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

/-- The paper suppresses rounding. Use the least integer at least αn,
    with α = (7.29 - 3)/4. -/
def cutSize (n : ℕ) : ℕ := (429 * n + 399) / 400

def joins (G : GraphEdges) (S T : Finset ℕ) : Prop :=
  ∃ i ∈ S, ∃ j ∈ T, (min i j, max i j) ∈ G

/-- Ordered disjoint pairs as in the two binomial factors. -/
noncomputable def emptyPairs (n : ℕ) (G : GraphEdges) : ℕ :=
  let sets := (Finset.range (vertexCount n)).powersetCard (cutSize n)
  ((sets.product sets).filter (fun z => Disjoint z.1 z.2 ∧ ¬ joins G z.1 z.2)).card

noncomputable def meanCount (n : ℕ) (X : GraphEdges → ℕ) : ℝ :=
  ∑ G ∈ (edgeSpace (vertexCount n)).powerset, mass n G * (X G : ℝ)

noncomputable def meanX (n : ℕ) : ℝ := meanCount n (emptyPairs n)

noncomputable def rate (c d : ℝ) : ℝ :=
  let a := (c - 3) / 4
  c * Real.log c - 2 * a * Real.log a - (c - 2*a) * Real.log (c - 2*a) - d * a^2

/-- Expectations in the proof of Lemma 2.2. With ceiling αn the factorials
    count the actual vertex subsets, and the exponent still bounds the
    empty-cut probability since the cut size is at least αn. -/
def claim_1 : Prop :=
  let c : ℝ := 729 / 100
  let d : ℝ := 514 / 100
  let a := (c - 3) / 4
  (∀ n : ℕ, 6 ≤ n →
    let m := vertexCount n
    let k := cutSize n
    meanCount n Finset.card = (Nat.choose m 2 : ℝ) * edgeProb n ∧
    meanX n = (Nat.choose m k : ℝ) * (Nat.choose (m - k) k : ℝ) *
      (1 - edgeProb n) ^ (k*k) ∧
    meanX n ≤ (Nat.factorial m : ℝ) /
      ((Nat.factorial k : ℝ)^2 * (Nat.factorial (m - 2*k) : ℝ)) *
      Real.exp (-d * a^2 * (n : ℝ))) ∧
  Tendsto (fun n : ℕ => meanCount n Finset.card / ((n : ℝ) * c^2 * d / 2))
    atTop (𝓝 1) ∧
  (∀ᶠ n : ℕ in atTop, meanX n ≤ Real.exp (rate c d * (n : ℝ))) ∧
  Tendsto meanX atTop (𝓝 0)

end Audit.A4784s14
