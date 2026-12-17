import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4031s15

open scoped Classical

def claim_1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.Connected →
    ∃ w : V, (∀ v : V, G.degree v ≤ G.degree w) ∧
      (∀ v : V, 0 < G.degree v) ∧
      ∀ lam : ℝ, 0 < lam →
        let V1 : Finset V := G.neighborFinset w
        let V2 : Finset V := Finset.univ.filter (fun v : V => G.dist w v = 2)
        let d : V → ℕ := fun v => G.degree v
        let f : V → ℕ := fun v => ((G.neighborFinset v).filter (fun y : V => y ∉ V1)).card
        (∏ v ∈ V1, Real.rpow ((d v : ℝ) * lam + 1) (1 / (d v : ℝ))) +
          lam * (∏ v ∈ V2, Real.rpow (((f v : ℝ) + 1) * lam + 1) (1 / ((f v : ℝ) + 1)) /
            Real.rpow (((d v : ℝ) + 1) * lam + 1) (1 / ((d v : ℝ) + 1))) ≥
        Real.rpow (((d w : ℝ) + 1) * lam + 1) (1 / ((d w : ℝ) + 1)) *
          (∏ v ∈ V1, Real.rpow (((d v : ℝ) + 1) * lam + 1) (1 / ((d v : ℝ) + 1)))

end Audit.A4031s15
