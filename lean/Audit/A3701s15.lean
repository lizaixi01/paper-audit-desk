import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3701s15

def claim_1 : Prop :=
  ∀ {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : V) (lam : ℝ),
    G.Connected →
    0 < lam →
    (∀ v : V, G.degree w ≤ G.degree v) →
    let V1 : Finset V := Finset.univ.filter (fun v => G.Adj w v)
    let V2 : Finset V := Finset.univ.filter (fun v =>
      ¬ G.Adj w v ∧ ∃ u : V, G.Adj w u ∧ G.Adj u v)
    let Delta : ℝ := (G.degree w : ℝ)
    let f : V → ℝ := fun v =>
      (((G.neighborFinset v).filter (fun u => ¬ G.Adj w u)).card : ℝ)
    (∏ v ∈ V1, ((G.degree v : ℝ) * lam + 1) ^ ((G.degree v : ℝ)⁻¹)) +
      lam * (∏ v ∈ V2,
        (((f v + 1) * lam + 1) ^ ((f v + 1)⁻¹)) /
        ((((G.degree v : ℝ) + 1) * lam + 1) ^ (((G.degree v : ℝ) + 1)⁻¹))) ≥
      ((Delta + 1) * lam + 1) ^ ((Delta + 1)⁻¹) *
        (∏ v ∈ V1, ((G.degree v : ℝ) * lam + 1) ^ ((G.degree v : ℝ)⁻¹))

end Audit.A3701s15
