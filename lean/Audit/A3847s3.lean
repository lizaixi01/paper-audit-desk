import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3847s3

noncomputable def lMAPE (p y : ℝ) : ℝ := |p - y| / |y|

noncomputable def lMAE (p y : ℝ) : ℝ := |p - y|

def modelClass (d : ℕ) (G : Set ((Fin d → ℝ) → ℝ)) (l : ℝ → ℝ → ℝ) :
    Set (((Fin d → ℝ) × ℝ) → ℝ) :=
  {h | ∃ g ∈ G, h = fun z => l (g z.1) z.2}

noncomputable def dissSup {α : Type*} (f g : α → ℝ) : ℝ :=
  sSup (Set.range fun z => |f z - g z|)

noncomputable def dissSupRes {α : Type*} (P : α → Prop) (f g : α → ℝ) : ℝ :=
  sSup {v : ℝ | ∃ z, P z ∧ v = |f z - g z|}

noncomputable def coveringNum {α : Type*} (F : Set α) (κ : α → α → ℝ) (ε : ℝ) : ℕ∞ :=
  sInf {p : ℕ∞ | ∃ s : Finset α, (s : Set α) ⊆ F ∧ (s.card : ℕ∞) = p ∧
    ∀ f ∈ F, ∃ g ∈ s, κ f g < ε}

def claim_1 : Prop :=
  ∀ (d : ℕ) (G : Set ((Fin d → ℝ) → ℝ)) (Y_L ε : ℝ),
    (∀ g ∈ G, Measurable g) →
    (∃ M : ℝ, ∀ g ∈ G, ∀ x, |g x| ≤ M) →
    0 < Y_L →
    0 < ε →
    coveringNum (modelClass d G lMAPE)
      (dissSupRes (fun z : (Fin d → ℝ) × ℝ => Y_L ≤ |z.2|)) ε ≤
    coveringNum (modelClass d G lMAE) dissSup (ε * Y_L)

end Audit.A3847s3
