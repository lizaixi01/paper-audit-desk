import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3637s92

noncomputable def IsWordMetric (Γ : Type) [Group Γ] [Countable Γ]
    (dΓ : Γ → Γ → ℝ) (S : Set Γ) (length : Γ → ℕ) : Prop :=
  (∀ g h : Γ, 0 ≤ dΓ g h) ∧
  (∀ g : Γ, dΓ g g = 0) ∧
  (∀ g h : Γ, dΓ g h = dΓ h g) ∧
  (∀ g h k : Γ, dΓ g k ≤ dΓ g h + dΓ h k) ∧
  (∀ a g h : Γ, dΓ (a * g) (a * h) = dΓ g h) ∧
  (∀ g : Γ, dΓ 1 g = (length g : ℝ)) ∧
  length 1 = 0 ∧
  (∀ k : ℕ, ∀ g : Γ, length g = k + 1 →
    ∃ s ∈ S, ∃ h : Γ, g = s * h ∧ length h = k) ∧
  (∀ r : ℝ, {g : Γ | dΓ 1 g ≤ r}.Finite)

noncomputable def IsCutoff (Γ : Type) [Group Γ] [Countable Γ]
    (X : Type) [TopologicalSpace X] (action : Γ → X → X) (c : X → ℝ) : Prop :=
  Continuous c ∧
  (∀ x : X, 0 ≤ c x) ∧
  IsCompact {x : X | c x ≠ 0} ∧
  (∀ x : X, ∑' g : Γ, c (action g x) = 1)

noncomputable def cutoffDist (Γ : Type) [Group Γ] [Countable Γ]
    (X : Type) (action : Γ → X → X) (dΓ : Γ → Γ → ℝ) (c : X → ℝ)
    (x y : X) : ℝ :=
  ∑' g : Γ, ∑' h : Γ, c (action g⁻¹ x) * c (action h⁻¹ y) * dΓ g h

def claim_1 : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [CompactSpace M] (dim : ℕ),
    (∀ x : M, ∃ U : Set M, IsOpen U ∧ x ∈ U ∧ Nonempty (U ≃ₜ (Fin dim → ℝ))) →
    ∀ (Γ : Type) [Group Γ] [Countable Γ],
    ∀ (X : Type) [TopologicalSpace X]
      (cover : X → M) (action : Γ → X → X),
      Continuous cover →
      Function.Surjective cover →
      (∀ x : X, action 1 x = x) →
      (∀ g h : Γ, ∀ x : X, action (g * h) x = action g (action h x)) →
      (∀ g : Γ, ∀ x : X, cover (action g x) = cover x) →
      (∀ x y : X, cover x = cover y ↔ ∃ g : Γ, y = action g x) →
      ∀ (dΓ : Γ → Γ → ℝ) (S : Set Γ) (length : Γ → ℕ),
        IsWordMetric Γ dΓ S length →
        ∀ c : X → ℝ, IsCutoff Γ X action c →
          (∀ g : Γ, ∀ x y : X,
            cutoffDist Γ X action dΓ c (action g x) (action g y) =
              cutoffDist Γ X action dΓ c x y) ∧
          Continuous (fun p : X × X =>
            cutoffDist Γ X action dΓ c p.1 p.2) ∧
          (∀ x : X, ∀ r : ℝ, 0 < r →
            IsCompact (closure {y : X |
              cutoffDist Γ X action dΓ c x y ≤ r})) ∧
          (∃ f : Γ → X, ∃ g : X → Γ, ∃ C : ℝ, 0 < C ∧
            (∀ x : Γ, dΓ x (g (f x)) ≤ C) ∧
            (∀ y : Γ, dΓ y (g (f y)) ≤ C) ∧
            (∀ x : X, cutoffDist Γ X action dΓ c x (f (g x)) ≤ C)) ∧
          (∀ (dΓ' : Γ → Γ → ℝ) (S' : Set Γ) (length' : Γ → ℕ),
            IsWordMetric Γ dΓ' S' length' →
            ∀ c' : X → ℝ, IsCutoff Γ X action c' →
              ∃ f : X → X, ∃ g : X → X, ∃ C : ℝ, 0 ≤ C ∧
                (∀ x : X,
                  cutoffDist Γ X action dΓ c x (g (f x)) ≤ C) ∧
                (∀ y : X,
                  cutoffDist Γ X action dΓ' c' y (g (f y)) ≤ C) ∧
                (∀ x : X,
                  cutoffDist Γ X action dΓ' c' x (f (g x)) ≤ C))

end Audit.A3637s92
