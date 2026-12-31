import Mathlib.Data.Fintype.Pi
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A11319s24

open scoped Classical

def parameters (α : ℝ) (ω d : ℕ) (δ κ : ℝ) : Prop :=
  4 < α ∧ 8 ≤ ω ∧ 0 < δ ∧ δ < 1 / (ω : ℝ) ∧
  0 < κ ∧ κ < δ / (2 * (ω : ℝ) + 2) ∧
  ((ω : ℝ) + 1) * 2 ^ (2 * ω + 45) ≤ Real.sqrt ((d : ℝ) - 1)

noncomputable def ellBase (N d : ℕ) (α : ℝ) : ℕ :=
  ⌈α * (Real.log (Real.log N) / Real.log ((d : ℝ) - 1))⌉₊

noncomputable def largeRadius (N d : ℕ) (κ : ℝ) : ℕ :=
  ⌊κ * (Real.log N / Real.log ((d : ℝ) - 1))⌋₊

noncomputable def cellScale (N d ℓ : ℕ) (δ : ℝ) : ℝ :=
  (d : ℝ) ^ (9 * ℓ) * (Real.log N) ^ δ

def semicircle (z m : ℂ) : Prop :=
  0 < z.im ∧ 0 < m.im ∧ m * (z + m) = -1

noncomputable def degree {N : ℕ} (A : Fin N → Fin N → Prop) (u : Fin N) : ℕ :=
  (Finset.univ.filter (fun v => A u v)).card

def regular {N : ℕ} (A : Fin N → Fin N → Prop) (d : ℕ) : Prop :=
  (∀ u : Fin N, ¬ A u u) ∧ (∀ u v : Fin N, A u v ↔ A v u) ∧
  ∀ u : Fin N, degree A u = d

def within {N : ℕ} (A : Fin N → Fin N → Prop) (k : ℕ) (x y : Fin N) : Prop :=
  ∃ n : ℕ, n ≤ k ∧ ∃ p : ℕ → Fin N, p 0 = x ∧ p n = y ∧
    ∀ t : ℕ, t < n → A (p t) (p (t + 1))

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

def removeVertices {N : ℕ} (A : Fin N → Fin N → Prop) (T : Finset (Fin N))
    (u v : Fin N) : Prop :=
  u ∉ T ∧ v ∉ T ∧ A u v

def shortEdges {N : ℕ} (A : Fin N → Fin N → Prop) (r : ℕ) (i j u v : Fin N) : Prop :=
  A u v ∧ ∃ a b : ℕ, a + 1 + b ≤ r ∧
    ((within A a i u ∧ within A b v j) ∨ (within A a i v ∧ within A b u j))

noncomputable def shiftedInverse {N : ℕ} (A : Fin N → Fin N → Prop) (d : ℕ)
    (z : ℂ) (shift : Fin N → ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  (Matrix.of (fun u v : Fin N =>
    (if A u v then (Real.sqrt ((d : ℝ) - 1) : ℂ)⁻¹ else 0) -
    (if u = v then z + shift u else 0)))⁻¹

noncomputable def green {N : ℕ} (A : Fin N → Fin N → Prop) (d : ℕ) (z : ℂ)
    (i j : Fin N) : ℂ :=
  shiftedInverse A d z (fun _ => 0) i j

noncomputable def localized {N : ℕ} (A : Fin N → Fin N → Prop) (d : ℕ) (z m : ℂ)
    (r : ℕ) (i j : Fin N) : ℂ :=
  let E := shortEdges A r i j
  shiftedInverse E d z
    (fun u => m * ((degree A u - degree E u : ℕ) : ℂ) / ((d : ℂ) - 1)) i j

def omegaPlus {N : ℕ} (A : Fin N → Fin N → Prop) (o : Fin N)
    (d ω ℓ R : ℕ) (δ : ℝ) (z m : ℂ) : Prop :=
  let T := ball A ℓ o
  let D := removeVertices A T
  let r := 2 * ℓ + 1
  barOmega A d ω R δ ∧
    ∀ i j : Fin N, i ∉ T → j ∉ T →
      ‖green D d z i j - localized D d z m r i j‖ ≤
        2 ^ 10 * ‖m‖ * (‖m‖ / Real.sqrt ((d : ℝ) - 1)) ^ r

def linked {N : ℕ} (D : Fin N → Fin N → Prop) (d : ℕ) (z : ℂ) (M : ℝ) (r : ℕ)
    (x y : Fin N) : Prop :=
  ∃ u v : Fin N, within D (4 * r) x u ∧ within D (4 * r) y v ∧
    M / Real.sqrt ((N : ℝ) * z.im) ≤ ‖green D d z u v‖

noncomputable def boundary {N : ℕ} (A : Fin N → Fin N → Prop) (T : Finset (Fin N)) :
    Finset (Fin N × Fin N) :=
  Finset.univ.filter (fun e : Fin N × Fin N => e.1 ∈ T ∧ e.2 ∉ T ∧ A e.1 e.2)

noncomputable def draws {N : ℕ} (D : Fin N → Fin N → Prop) (μ : ℕ) :
    Finset (Fin μ → Fin N × Fin N) :=
  Finset.univ.filter (fun S => ∀ i : Fin μ, D (S i).1 (S i).2)

noncomputable def linkProbability {N : ℕ} (D : Fin N → Fin N → Prop)
    (d : ℕ) (z : ℂ) (M : ℝ) (r μ : ℕ) (i : Fin μ) (x : Fin N) : ℝ :=
  let Ω := draws D μ
  ((Ω.filter (fun S => linked D d z M r (S i).1 x)).card : ℝ) / (Ω.card : ℝ)

def claim_1 : Prop :=
  ∀ (α : ℝ) (ω d : ℕ) (δ κ : ℝ), parameters α ω d δ κ →
    ∃ N₀ : ℕ, 2 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N → Even (N * d) →
      ∀ ℓ : ℕ, ellBase N d α ≤ ℓ → ℓ ≤ 2 * ellBase N d α →
        ∀ z m : ℂ, semicircle z m →
          ∀ (A : Fin N → Fin N → Prop) (o : Fin N), o.val = 0 →
            omegaPlus A o d ω ℓ (largeRadius N d κ) δ z m →
              let T := ball A ℓ o
              let D := removeVertices A T
              let r := 2 * ℓ + 1
              let M := cellScale N d ℓ δ
              let μ := (boundary A T).card
              ∀ x : Fin N, x ∉ T → ∀ i : Fin μ,
                linkProbability D d z M r μ i x ≤
                  16 * ((d : ℝ) - 1) ^ (8 * r) / M ^ 2

end Audit.A11319s24
