import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3847s5

noncomputable def mapeIndicator (p y t : ℝ) : Bool :=
  if y = 0 then decide (p = 0 ∧ t ≤ 1) else decide (t ≤ |p - y| / |y|)

noncomputable def maeIndicator (p y t : ℝ) : Bool :=
  decide (t ≤ |p - y|)

noncomputable def mapeClass {d : ℕ} (G : Set ((Fin d → ℝ) → ℝ)) :
    Set ((Fin d → ℝ) × ℝ × ℝ → Bool) :=
  {h | ∃ g ∈ G, ∀ x y t, h (x, y, t) = mapeIndicator (g x) y t}

noncomputable def maeClass {d : ℕ} (G : Set ((Fin d → ℝ) → ℝ)) :
    Set ((Fin d → ℝ) × ℝ × ℝ → Bool) :=
  {h | ∃ g ∈ G, ∀ x y t, h (x, y, t) = maeIndicator (g x) y t}

noncomputable def shatters {α : Type*} (F : Set (α → Bool)) (n : ℕ) : Prop :=
  ∃ points : Fin n → α,
    ∀ θ : Fin n → Bool, ∃ f ∈ F, ∀ i, f (points i) = θ i

noncomputable def vcDim {α : Type*} (F : Set (α → Bool)) : ENat :=
  sSup {v | ∃ n : ℕ, v = n ∧ shatters F n}

noncomputable def claim_1 : Prop :=
  ∀ (d : ℕ) (G : Set ((Fin d → ℝ) → ℝ)),
    vcDim (mapeClass G) ≤ vcDim (maeClass G)

end Audit.A3847s5
