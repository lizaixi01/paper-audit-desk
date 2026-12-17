import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3780s83

open scoped BigOperators

noncomputable def relationHomCount {V W : Type} (a : V → V → Prop) (b : W → W → Prop) : ℕ :=
  Nat.card {f : V → W // ∀ x y, a x y → b (f x) (f y)}

def oppositeParts {p q : ℕ} : (Fin p ⊕ Fin q) → (Fin p ⊕ Fin q) → Prop
  | .inl _, .inr _ => True
  | .inr _, .inl _ => True
  | .inl _, .inl _ => False
  | .inr _, .inr _ => False

noncomputable def claim_1 : Prop := by
  classical
  exact ∀ (n m : ℕ) (G : SimpleGraph (Fin n)) (H : Fin m → Fin m → Prop),
    Symmetric H → G.CliqueFree 3 →
    (relationHomCount G.Adj H : ℝ) ≤
      ∏ u : Fin n, ∏ v ∈ Finset.univ.filter (fun v : Fin n => u < v ∧ G.Adj u v),
        (relationHomCount (@oppositeParts (G.degree u) (G.degree v)) H : ℝ) ^
          (1 / ((G.degree u : ℝ) * (G.degree v : ℝ)))

end Audit.A3780s83
