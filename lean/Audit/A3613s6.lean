import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3613s6

noncomputable def Zpart {α β : Type} [Fintype α] [DecidableEq α] [Fintype β]
    (EG : α → α → Prop) (EH : β → β → Prop) (act : β → ℝ) : ℝ := by
  classical
  exact ∑ f ∈ Finset.univ.filter (fun f : α → β => ∀ u v, EG u v → EH (f u) (f v)),
    ∏ v, act (f v)

def KddAdj (d : ℕ) (a b : Bool × Fin d) : Prop := a.1 ≠ b.1

def claim_1 : Prop :=
  ∀ (N d : ℕ) (α : Type) [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) [DecidableRel G.Adj],
    Fintype.card α = N →
    (∀ v, G.degree v = d) →
    (∃ c : α → Bool, ∀ u v, G.Adj u v → c u ≠ c v) →
    ∀ (β : Type) [Fintype β] [DecidableEq β] (EH : β → β → Prop),
      (∀ a b, EH a b → EH b a) →
      ∀ act : β → ℝ, (∀ i, 0 < act i) →
        Zpart G.Adj EH act ≤
          (Zpart (KddAdj d) EH act) ^ ((N : ℝ) / (2 * (d : ℝ)))

end Audit.A3613s6
