import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3024s6

noncomputable def dist (p q : ℝ × ℝ) : ℝ :=
  Real.sqrt ((p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2)

noncomputable def H : Set (ℝ × ℝ) :=
  {((0 : ℝ), (0 : ℝ)),
   ((1 : ℝ), (0 : ℝ)),
   ((1 / 2 : ℝ), (Real.sqrt 3 / 2 : ℝ)),
   ((-1 / 2 : ℝ), (Real.sqrt 3 / 2 : ℝ)),
   ((-1 : ℝ), (0 : ℝ)),
   ((-1 / 2 : ℝ), (-Real.sqrt 3 / 2 : ℝ)),
   ((1 / 2 : ℝ), (-Real.sqrt 3 / 2 : ℝ))}

noncomputable def IsometryPlane (f : ℝ × ℝ → ℝ × ℝ) : Prop :=
  ∀ p q : ℝ × ℝ, dist (f p) (f q) = dist p q

noncomputable def IsCopyOfH (s : Set (ℝ × ℝ)) : Prop :=
  ∃ f : ℝ × ℝ → ℝ × ℝ,
    IsometryPlane f ∧ ∀ x : ℝ × ℝ, x ∈ s ↔ ∃ h ∈ H, f h = x

noncomputable def MonoTriple (s : Set (ℝ × ℝ)) (c : ℝ × ℝ → Fin 4) : Prop :=
  ∃ p ∈ s, ∃ q ∈ s, ∃ r ∈ s,
    p ≠ q ∧ p ≠ r ∧ q ≠ r ∧ c p = c q ∧ c q = c r

noncomputable def Proper4 (c : ℝ × ℝ → Fin 4) (L : Set (ℝ × ℝ)) : Prop :=
  ∀ p ∈ L, ∀ q ∈ L, dist p q = 1 → c p ≠ c q

noncomputable def DiagForced (K : Set (ℝ × ℝ)) (A B : ℝ × ℝ)
    (copies : Set (Set (ℝ × ℝ))) : Prop :=
  (∀ s ∈ copies, IsCopyOfH s ∧ s ⊆ K) ∧
  ∀ c : ℝ × ℝ → Fin 4,
    Proper4 c K →
    (∀ s ∈ copies, ¬ MonoTriple s c) →
    c A = c B

noncomputable def claim_1 : Prop :=
  ∀ (K₁ K₂ : Set (ℝ × ℝ))
    (copies₁ copies₂ : Set (Set (ℝ × ℝ)))
    (A B B' : ℝ × ℝ),
    copies₁.ncard = 26 ∧
    copies₂.ncard = 26 ∧
    Disjoint copies₁ copies₂ ∧
    dist B B' = 1 ∧
    DiagForced K₁ A B copies₁ ∧
    DiagForced K₂ A B' copies₂ →
    ¬ ∃ c : ℝ × ℝ → Fin 4,
      Proper4 c (K₁ ∪ K₂) ∧
      ∀ s ∈ copies₁ ∪ copies₂, ¬ MonoTriple s c

end Audit.A3024s6
