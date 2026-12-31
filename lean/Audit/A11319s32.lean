import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A11319s32

open scoped Classical

def parameters (α : ℝ) (ω d : ℕ) (δ κ : ℝ) : Prop :=
  4 < α ∧ 8 ≤ ω ∧ 0 < δ ∧ δ < 1 / (ω : ℝ) ∧
  0 < κ ∧ κ < δ / (2 * (ω : ℝ) + 2) ∧
  ((ω : ℝ) + 1) * 2 ^ (2 * ω + 45) ≤ Real.sqrt ((d : ℝ) - 1)

noncomputable def ellBase (N d : ℕ) (α : ℝ) : ℕ :=
  ⌈α * (Real.log (Real.log N) / Real.log ((d : ℝ) - 1))⌉₊

noncomputable def largeRadius (N d : ℕ) (κ : ℝ) : ℕ :=
  ⌊κ * (Real.log N / Real.log ((d : ℝ) - 1))⌋₊

def semicircle (z m : ℂ) : Prop :=
  0 < z.im ∧ 0 < m.im ∧ ‖m‖ < 1 ∧ m * (z + m) = -1

noncomputable def degree {N : ℕ} (A : Fin N → Fin N → Prop) (u : Fin N) : ℕ :=
  (Finset.univ.filter (fun v => A u v)).card

def regular {N : ℕ} (A : Fin N → Fin N → Prop) (d : ℕ) : Prop :=
  (∀ u : Fin N, ¬ A u u) ∧ (∀ u v : Fin N, A u v ↔ A v u) ∧
  ∀ u : Fin N, degree A u = d

def within {N : ℕ} (A : Fin N → Fin N → Prop) (k : ℕ) (x y : Fin N) : Prop :=
  ∃ n : ℕ, n ≤ k ∧ ∃ p : ℕ → Fin N, p 0 = x ∧ p n = y ∧
    ∀ t : ℕ, t < n → A (p t) (p (t + 1))

def layer {N : ℕ} (A : Fin N → Fin N → Prop) (o : Fin N) (j : ℕ) (x : Fin N) : Prop :=
  within A j o x ∧ ∀ h : ℕ, h < j → ¬ within A h o x

noncomputable def ball {N : ℕ} (A : Fin N → Fin N → Prop) (k : ℕ) (x : Fin N) :
    Finset (Fin N) :=
  Finset.univ.filter (fun y => within A k x y)

noncomputable def ballExcess {N : ℕ} (A : Fin N → Fin N → Prop) (R : ℕ) (x : Fin N) : ℕ :=
  let B := ball A R x
  let edges := Finset.univ.filter (fun e : Fin N × Fin N =>
    e.1 < e.2 ∧ e.1 ∈ B ∧ e.2 ∈ B ∧ A e.1 e.2)
  edges.card + 1 - B.card

def barOmega {N : ℕ} (A : Fin N → Fin N → Prop) (d ω R : ℕ) (δ : ℝ) : Prop :=
  regular A d ∧ (∀ x : Fin N, ballExcess A R x ≤ ω) ∧
  ((Finset.univ.filter (fun x : Fin N => 0 < ballExcess A R x)).card : ℝ) ≤ (N : ℝ) ^ δ

noncomputable def extensionGreen {N : ℕ} (A : Fin N → Fin N → Prop) (o : Fin N)
    (R d : ℕ) (z m : ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  let B := ball A R o
  let G₀ := fun u v : Fin N => u ∈ B ∧ v ∈ B ∧ A u v
  let shift := fun u : Fin N =>
    if u ∈ B then m * ((d - degree G₀ u : ℕ) : ℂ) / ((d : ℂ) - 1) else 0
  (Matrix.of (fun u v : Fin N =>
    (if G₀ u v then (Real.sqrt ((d : ℝ) - 1) : ℂ)⁻¹ else 0) -
    (if u = v then z + shift u else 0)))⁻¹

-- A denotes the switched graph in the localization preceding Lemma 13.3.
def claim_1 : Prop :=
  ∀ (α : ℝ) (ω d : ℕ) (δ κ : ℝ), parameters α ω d δ κ →
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even (N * d) →
    let ℓ₀ := ellBase N d α
    let R := largeRadius N d κ
    ∀ (ℓ : ℕ) (A : Fin N → Fin N → Prop) (o : Fin N) (z m : ℂ),
    ℓ₀ ≤ ℓ → ℓ ≤ 2 * ℓ₀ → barOmega A d ω R δ → o.val = 0 → semicircle z m →
    let r := 2 * ℓ + 1
    ballExcess A (3 * r) o ≤ ω →
    let P := extensionGreen A o (3 * r) d z m
    let T := ball A ℓ o
    let E := Finset.univ.filter (fun e : Fin N × Fin N => e.1 ∈ T ∧ e.2 ∉ T ∧ A e.1 e.2)
    ∀ (ℓ₁ : ℕ) (x : Fin N), ℓ₁ ≤ ℓ → layer A o ℓ₁ x →
      ((∑ e ∈ E, ‖P e.1 x‖) ≤
        ((ω : ℝ) + 1) * 2 ^ (ω + 3) * ((ℓ₁ : ℝ) + 1) * ‖m‖ ^ (ℓ - ℓ₁ + 1) *
          ((d : ℝ) - 1) ^ (((ℓ : ℝ) - ℓ₁) / 2 + 1)) ∧
      ∀ (ℓ₂ : ℕ) (y : Fin N), ℓ₂ ≤ ℓ₁ → layer A o ℓ₂ y →
        (∑ e ∈ E, ‖P e.1 x‖ * ‖P e.1 y‖) ≤
          ((ω : ℝ) + 1) ^ 2 * 2 ^ (2 * ω + 6) * ((ℓ₁ : ℝ) - ℓ₂ + 2) /
            ((d : ℝ) - 1) ^ (((ℓ₁ : ℝ) - ℓ₂) / 2 - 1) *
          ‖m‖ ^ (2 * ℓ - ℓ₁ - ℓ₂ + 2)

end Audit.A11319s32
