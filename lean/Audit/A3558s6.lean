import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3558s6

noncomputable def X (d : ℕ) (g : EuclideanSpace ℝ (Fin d) → EReal) :
    Set (EuclideanSpace ℝ (Fin d)) := {x | g x < ⊤}

noncomputable def subdiff (d : ℕ) (g : EuclideanSpace ℝ (Fin d) → EReal)
    (x : EuclideanSpace ℝ (Fin d)) : Set (EuclideanSpace ℝ (Fin d)) :=
  {ζ | ∀ x' : EuclideanSpace ℝ (Fin d),
    g x + ((inner ℝ ζ (x' - x) : ℝ) : EReal) ≤ g x'}

noncomputable def normalCone (d : ℕ) (S : Set (EuclideanSpace ℝ (Fin d)))
    (x : EuclideanSpace ℝ (Fin d)) : Set (EuclideanSpace ℝ (Fin d)) :=
  {ζ | ∀ y ∈ S, inner ℝ ζ (y - x) ≤ 0}

noncomputable def ballM (d : ℕ) (M : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {ζ | ‖ζ‖ ≤ M}

noncomputable def setSum (d : ℕ) (A B : Set (EuclideanSpace ℝ (Fin d))) :
    Set (EuclideanSpace ℝ (Fin d)) := {ζ | ∃ a ∈ A, ∃ b ∈ B, ζ = a + b}

noncomputable def properEReal (d : ℕ) (g : EuclideanSpace ℝ (Fin d) → EReal) : Prop :=
  (∀ x, g x ≠ ⊥) ∧ ∃ x, g x < ⊤

noncomputable def lscEReal (d : ℕ) (g : EuclideanSpace ℝ (Fin d) → EReal) : Prop :=
  ∀ x : EuclideanSpace ℝ (Fin d), ∀ a : ℝ, (a : EReal) < g x →
    ∃ ε > 0, ∀ y : EuclideanSpace ℝ (Fin d), dist y x < ε → (a : EReal) < g y

noncomputable def convexEReal (d : ℕ) (g : EuclideanSpace ℝ (Fin d) → EReal) : Prop :=
  Convex ℝ (X d g) ∧
  ∀ x y : EuclideanSpace ℝ (Fin d), g x < ⊤ → g y < ⊤ →
    ∀ t ∈ Set.Icc (0 : ℝ) 1,
      g (t • x + (1 - t) • y) ≤ (t : EReal) * g x + ((1 - t : ℝ) : EReal) * g y

noncomputable def LSmooth (d : ℕ) (h : EuclideanSpace ℝ (Fin d) → ℝ) (L : ℝ) : Prop :=
  Differentiable ℝ h ∧
  ∀ x x' : EuclideanSpace ℝ (Fin d),
    h x ≤ h x' + fderiv ℝ h x' (x - x') + L / 2 * ‖x' - x‖ ^ 2

noncomputable def weaklyConvexReal (d : ℕ) (h : EuclideanSpace ℝ (Fin d) → ℝ) (ρ : ℝ) : Prop :=
  ConvexOn ℝ Set.univ (fun x => h x + ρ / 2 * ‖x‖ ^ 2)

noncomputable def assumptionStochastic (d m n : ℕ)
    (f c : ℕ → EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → EReal) (L_f L_c : ℕ → ℝ) (G M : ℝ) : Prop :=
  (∀ i ≤ m, 0 ≤ L_f i ∧ ContDiff ℝ 1 (f i) ∧ LSmooth d (f i) (L_f i)) ∧
  (∀ j, 1 ≤ j → j ≤ n → 0 ≤ L_c j ∧ ContDiff ℝ 1 (c j) ∧ LSmooth d (c j) (L_c j)) ∧
  properEReal d g ∧ lscEReal d g ∧ convexEReal d g ∧
  IsCompact (X d g) ∧
  (∀ x ∈ X d g, |EReal.toReal (g x)| ≤ G ∧ (subdiff d g x).Nonempty ∧
    subdiff d g x ⊆ setSum d (normalCone d (X d g) x) (ballM d M))

noncomputable def assumptionNonconvexConstraintNew (d m n : ℕ)
    (f c : ℕ → EuclideanSpace ℝ (Fin d) → ℝ) (ρ σ : ℕ → ℝ) : Prop :=
  (∀ i ≤ m, 0 ≤ ρ i ∧ weaklyConvexReal d (f i) (ρ i)) ∧
  (∀ j, 1 ≤ j → j ≤ n → 0 ≤ σ j ∧ weaklyConvexReal d (c j) (σ j))

noncomputable def boundF (d m : ℕ) (f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → EReal) (B_f : ℕ → ℝ) : Prop :=
  ∀ i ≤ m, ∀ x ∈ X d g, |f i x| ≤ B_f i ∧ ‖fderiv ℝ (f i) x‖ ≤ B_f i

noncomputable def boundC (d n : ℕ) (c : ℕ → EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → EReal) (B_c : ℕ → ℝ) : Prop :=
  ∀ j, 1 ≤ j → j ≤ n → ∀ x ∈ X d g, |c j x| ≤ B_c j ∧ ‖fderiv ℝ (c j) x‖ ≤ B_c j

noncomputable def claim_1 : Prop :=
  ∀ (d m n : ℕ)
    (f c : ℕ → EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → EReal)
    (L_f L_c ρ σ B_f B_c : ℕ → ℝ) (G M : ℝ),
    assumptionStochastic d m n f c g L_f L_c G M →
    assumptionNonconvexConstraintNew d m n f c ρ σ →
    boundF d m f g B_f →
    boundC d n c g B_c →
    ∀ β : ℝ, β > 0 →
      (∀ i, 1 ≤ i → i ≤ m →
        weaklyConvexReal d (fun x => β / 2 * (max 0 (f i x)) ^ 2) (β * ρ i * B_f i)) ∧
      (∀ j, 1 ≤ j → j ≤ n →
        weaklyConvexReal d (fun x => β / 2 * (c j x) ^ 2) (β * σ j * B_c j))

end Audit.A3558s6
