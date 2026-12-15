import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3837s14

open Classical

variable {α : Type*} [Fintype α] [DecidableEq α]

def Indep (G : SimpleGraph α) (s : Finset α) : Prop :=
  ∀ u ∈ s, ∀ v ∈ s, u ≠ v → ¬ G.Adj u v

noncomputable def Pdel (G : SimpleGraph α) (S : Finset α) (lam : ℝ) : ℝ :=
  ∑ s ∈ Finset.univ.filter (fun s => Indep G s ∧ ∀ x ∈ s, x ∉ S),
    lam ^ (s.card : ℝ)

noncomputable def Vlayer (G : SimpleGraph α) (w : α) (k : ℕ) : Finset α :=
  Finset.univ.filter (fun v => G.dist w v = (k : ℕ∞))

noncomputable def Vge (G : SimpleGraph α) (w : α) (k : ℕ) : Finset α :=
  Finset.univ.filter (fun v => (k : ℕ∞) ≤ G.dist w v)

noncomputable def fdeg (G : SimpleGraph α) (w : α) (v : α) : ℕ :=
  ((G.neighborFinset v).filter (fun u => u ∉ Vlayer G w 1)).card

noncomputable def claim_1 : Prop :=
  ∀ {α : Type*} [Fintype α] [DecidableEq α] (G : SimpleGraph α),
    G.Connected →
    ∀ lam : ℝ, lam > 0 →
      ∀ w : α, (∀ v : α, G.degree v ≤ G.degree w) →
        lam * Pdel G ({w} ∪ G.neighborFinset w) lam
          = lam
              * (∏ v ∈ Vlayer G w 2,
                  (((fdeg G w v + 1 : ℕ) : ℝ) * lam + 1)
                    ^ (1 / ((fdeg G w v + 1 : ℕ) : ℝ)))
              * ∏ v ∈ Vge G w 3,
                  (((G.degree v + 1 : ℕ) : ℝ) * lam + 1)
                    ^ (1 / ((G.degree v + 1 : ℕ) : ℝ))

end Audit.A3837s14
