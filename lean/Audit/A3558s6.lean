import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3558s6

noncomputable abbrev E (d : ℕ) : Type := EuclideanSpace ℝ (Fin d)

noncomputable def ip {d : ℕ} (x y : E d) : ℝ := @inner ℝ _ _ x y

noncomputable def domG {d : ℕ} (g : E d → EReal) : Set (E d) := {x | g x < ⊤}

noncomputable def subdiffER {d : ℕ} (g : E d → EReal) (x : E d) : Set (E d) :=
  {ζ | ∀ x' : E d, g x + ((ip ζ (x' - x) : ℝ) : EReal) ≤ g x'}

noncomputable def normalConeSet {d : ℕ} (X : Set (E d)) (x : E d) : Set (E d) :=
  {v | ∀ y ∈ X, ip v (y - x) ≤ 0}

noncomputable def setSum {d : ℕ} (A B : Set (E d)) : Set (E d) :=
  {v | ∃ a ∈ A, ∃ b ∈ B, v = a + b}

noncomputable def smoothFun {d : ℕ} (h : E d → ℝ) (L : ℝ) : Prop :=
  Differentiable ℝ h ∧
    ∀ x x' : E d,
      h x ≤ h x' + fderiv ℝ h x' (x - x') + (L / 2) * ‖x' - x‖ ^ 2

noncomputable def weaklyConvexFun {d : ℕ} (h : E d → ℝ) (ρ : ℝ) : Prop :=
  ConvexOn ℝ Set.univ (fun x : E d => h x + (ρ / 2) * ‖x‖ ^ 2)

noncomputable def claim_1 : Prop :=
  ∀ (d m n : ℕ)
    (f : Fin (m + 1) → E d → ℝ) (c : Fin n → E d → ℝ) (g : E d → EReal)
    (Lf : Fin (m + 1) → ℝ) (Lc : Fin n → ℝ)
    (ρ : Fin (m + 1) → ℝ) (σ : Fin n → ℝ)
    (Bf : Fin (m + 1) → ℝ) (Bc : Fin n → ℝ) (G M D : ℝ),
    (∀ x : E d, g x ≠ ⊥) →
    (∃ x : E d, g x ≠ ⊤) →
    LowerSemicontinuous g →
    Convex ℝ (domG g) →
    (∀ x y : E d, g x < ⊤ → g y < ⊤ →
      ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
        g (a • x + b • y) ≤ (a : EReal) * g x + (b : EReal) * g y) →
    (∀ i : Fin (m + 1), 0 ≤ Lf i ∧ smoothFun (f i) (Lf i)) →
    (∀ j : Fin n, 0 ≤ Lc j ∧ smoothFun (c j) (Lc j)) →
    IsCompact (domG g) →
    IsGreatest {r : ℝ | ∃ x ∈ domG g, ∃ y ∈ domG g, r = ‖x - y‖} D →
    (∀ x ∈ domG g, |(g x).toReal| ≤ G) →
    (∀ x ∈ domG g, (subdiffER g x).Nonempty) →
    (∀ x ∈ domG g, subdiffER g x ⊆ setSum (normalConeSet (domG g) x) {v : E d | ‖v‖ ≤ M}) →
    (∀ i : Fin (m + 1), 0 ≤ ρ i ∧ weaklyConvexFun (f i) (ρ i)) →
    (∀ j : Fin n, 0 ≤ σ j ∧ weaklyConvexFun (c j) (σ j)) →
    (∀ i : Fin (m + 1), ∀ x ∈ domG g, |f i x| ≤ Bf i ∧ ‖fderiv ℝ (f i) x‖ ≤ Bf i) →
    (∀ j : Fin n, ∀ x ∈ domG g, |c j x| ≤ Bc j ∧ ‖fderiv ℝ (c j) x‖ ≤ Bc j) →
    ∀ β : ℝ, 0 < β →
      (∀ i : Fin (m + 1), 1 ≤ i.val →
        weaklyConvexFun (fun x : E d => β / 2 * (max (f i x) 0) ^ 2) (β * ρ i * Bf i)) ∧
      (∀ j : Fin n,
        weaklyConvexFun (fun x : E d => β / 2 * (c j x) ^ 2) (β * σ j * Bc j))

end Audit.A3558s6
