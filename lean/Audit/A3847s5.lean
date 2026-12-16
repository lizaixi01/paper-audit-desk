import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3847s5

noncomputable def lMAPE (p y : ℝ) : EReal :=
  if y = 0 then if p = 0 then 1 else ⊤ else (|p - y| / |y| : ℝ)

noncomputable def lMAE (p y : ℝ) : EReal := (|p - y| : ℝ)

noncomputable def HPlus (d : ℕ) (G : Set (EuclideanSpace ℝ (Fin d) → ℝ))
    (l : ℝ → ℝ → EReal) :
    Set (EuclideanSpace ℝ (Fin d) × ℝ × ℝ → ℝ) :=
  {h | ∃ g ∈ G, h = fun z => if (z.2.2 : EReal) ≤ l (g z.1) z.2.1 then 1 else 0}

noncomputable def shatterCoeff (α : Type*) (F : Set (α → ℝ)) (n : ℕ) : ℕ∞ :=
  ⨆ (s : Finset α) (_ : s.card = n),
    (Set.ncard {θ : α → Fin 2 | ∃ f ∈ F, ∀ z ∈ s, θ z = if f z = 1 then 1 else 0} : ℕ∞)

noncomputable def VCDim (α : Type*) (F : Set (α → ℝ)) : ℕ∞ :=
  ⨆ (n : ℕ) (_ : 0 < n) (_ : shatterCoeff α F n = (2 ^ n : ℕ)), (n : ℕ∞)

def claim_1 : Prop :=
  ∀ (d : ℕ) (G : Set (EuclideanSpace ℝ (Fin d) → ℝ)),
    VCDim (EuclideanSpace ℝ (Fin d) × ℝ × ℝ) (HPlus d G lMAPE) ≤
      VCDim (EuclideanSpace ℝ (Fin d) × ℝ × ℝ) (HPlus d G lMAE)

end Audit.A3847s5
