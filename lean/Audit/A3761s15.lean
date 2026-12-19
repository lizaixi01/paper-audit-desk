import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3761s15

open scoped Classical

set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
    G.Connected →
    let d : V → ℕ := fun v => (Finset.univ.filter (fun x => G.Adj v x)).card
    ∀ (Δ : ℕ) (w : V),
      (∀ v : V, d v ≤ Δ) →
      d w = Δ →
      ∀ (lam : ℝ), 0 < lam →
        let V1 : Finset V := Finset.univ.filter (fun x => G.Adj w x)
        let rest : Finset V := Finset.univ \ insert w V1
        let V2 : Finset V := rest.filter (fun u => ∃ v ∈ V1, G.Adj u v)
        let f : V → ℕ := fun v => (rest.filter (fun x => G.Adj v x)).card
        (∏ v ∈ V1, ((d v : ℝ) * lam + 1) ^ ((1 : ℝ) / (d v : ℝ))) +
          lam * (∏ v ∈ V2,
            (((f v : ℝ) + 1) * lam + 1) ^ ((1 : ℝ) / ((f v : ℝ) + 1)) /
              (((d v : ℝ) + 1) * lam + 1) ^ ((1 : ℝ) / ((d v : ℝ) + 1))) ≥
          (((Δ : ℝ) + 1) * lam + 1) ^ ((1 : ℝ) / ((Δ : ℝ) + 1)) *
            (∏ v ∈ V1, ((d v : ℝ) * lam + 1) ^ ((1 : ℝ) / (d v : ℝ)))

end Audit.A3761s15
