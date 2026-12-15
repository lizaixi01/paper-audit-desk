import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3835s11

def claim_1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    Nonempty V →
    G.maxDegree - G.minDegree = 1 →
    let n := (Fintype.card V : ℚ)
    let δ := (G.minDegree : ℚ)
    let Δ := (G.maxDegree : ℚ)
    let k := ((Finset.univ.filter (fun v => (G.degree v : ℚ) = Δ)).card : ℚ)
    let m := (G.edgeFinset.card : ℚ)
    (2 * m / n = δ + k / n) ∧
      ((1 / n) * ∑ v : V, ((G.degree v : ℚ) - 2 * m / n) ^ 2 = k * (n - k) / n ^ 2)

end Audit.A3835s11
