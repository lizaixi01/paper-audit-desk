import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10246s19

def dot (d : ℕ) (x y : Fin d → ℝ) : ℝ :=
  ∑ i : Fin d, x i * y i

def quadForm {d : ℕ} (H : Matrix (Fin d) (Fin d) ℝ) (x : Fin d → ℝ) : ℝ :=
  ∑ i : Fin d, ∑ j : Fin d, x i * H i j * x j

def IsGradientAt {d : ℕ} (f : (Fin d → ℝ) → ℝ) (x g : Fin d → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ y : Fin d → ℝ,
    0 < ‖y - x‖ → ‖y - x‖ < δ →
      |f y - f x - dot d g (y - x)| ≤ ε * ‖y - x‖

def IsHessianAtZero {d : ℕ} (f : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ)
    (H : Matrix (Fin d) (Fin d) ℝ) : Prop :=
  (∀ i j : Fin d, H i j = H j i) ∧
  f x = 0 ∧
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ y : Fin d → ℝ,
    0 < ‖y - x‖ → ‖y - x‖ < δ →
      |f y - (1 / 2 : ℝ) * quadForm H (y - x)| ≤ ε * (‖y - x‖) ^ 2

def IsPosSemiDef {d : ℕ} (H : Matrix (Fin d) (Fin d) ℝ) : Prop :=
  (∀ i j : Fin d, H i j = H j i) ∧
  ∀ x : Fin d → ℝ, 0 ≤ quadForm H x

def IsPosDef {d : ℕ} (H : Matrix (Fin d) (Fin d) ℝ) : Prop :=
  (∀ i j : Fin d, H i j = H j i) ∧
  ∀ x : Fin d → ℝ, x ≠ 0 → 0 < quadForm H x

def IsConvexSet {d : ℕ} (S : Set (Fin d → ℝ)) : Prop :=
  ∀ x : Fin d → ℝ, x ∈ S → ∀ y : Fin d → ℝ, y ∈ S →
    ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
      a • x + b • y ∈ S

def feasibleSet {d m : ℕ} (θk : Fin d → ℝ)
    (H : Matrix (Fin d) (Fin d) ℝ) (b : Fin m → Fin d → ℝ)
    (c : Fin m → ℝ) (δ : ℝ) : Set (Fin d → ℝ) :=
  {θ : Fin d → ℝ |
    (∀ i : Fin m, c i + dot d (b i) (θ - θk) ≤ 0) ∧
      (1 / 2 : ℝ) * quadForm H (θ - θk) ≤ δ}

def claim_1 : Prop :=
  (∀ (d : ℕ) (θk : Fin d → ℝ) (kl : (Fin d → ℝ) → ℝ)
      (H : Matrix (Fin d) (Fin d) ℝ),
      (∀ z : Fin d → ℝ, 0 ≤ kl z) →
      IsHessianAtZero kl θk H →
      IsPosSemiDef H) ∧
  (∀ (d m : ℕ) (θk : Fin d → ℝ)
      (objective : (Fin d → ℝ) → ℝ)
      (violation : Fin m → (Fin d → ℝ) → ℝ)
      (g : Fin d → ℝ) (b : Fin m → Fin d → ℝ)
      (kl : (Fin d → ℝ) → ℝ)
      (H : Matrix (Fin d) (Fin d) ℝ) (δ : ℝ),
      (∀ z : Fin d → ℝ, 0 ≤ kl z) →
      IsHessianAtZero kl θk H →
      IsGradientAt objective θk g →
      (∀ i : Fin m, IsGradientAt (violation i) θk (b i)) →
      IsPosDef H →
      0 < δ →
      IsConvexSet (feasibleSet θk H b (fun i : Fin m => violation i θk) δ))

end Audit.A10246s19
