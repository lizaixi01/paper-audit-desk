import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A11319s46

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

-- Section 16 explicitly recalls the parameter convention in Section 3.
def admissible16 (N d ℓ : ℕ) (α : ℝ) : Prop :=
  d < N ∧ Even (N * d) ∧ ellBase N d α ≤ ℓ ∧ ℓ ≤ 2 * ellBase N d α

def domainStar (N d : ℕ) (α : ℝ) (z : ℂ) : Prop :=
  0 < z.im ∧ ‖z‖ ≤ 2 * (d : ℝ) ∧
  (Real.log N) ^ (48 * α + 1) / N ≤ z.im ∧
  (Real.log N) ^ (-α / 2 + 1) ≤ ‖z - 2‖ ∧
  (Real.log N) ^ (-α / 2 + 1) ≤ ‖z + 2‖

def omega {N : ℕ} (A : Fin N → Fin N → Prop) (d ω ℓ R : ℕ)
    (δ : ℝ) (z m : ℂ) : Prop :=
  let r := 2 * ℓ + 1
  barOmega A d ω R δ ∧
    ∀ i j : Fin N, ‖green A d z i j - localized A d z m r i j‖ ≤
      ‖m‖ * (‖m‖ / Real.sqrt ((d : ℝ) - 1)) ^ r

noncomputable def regularGraphs (N d : ℕ) : Finset (Fin N → Fin N → Prop) :=
  Finset.univ.filter (fun A => regular A d)

noncomputable def mKesten (d : ℕ) (m : ℂ) : ℂ :=
  m / (1 - m ^ 2 / ((d : ℂ) - 1))

noncomputable def cavityAverage {N : ℕ} (A : Fin N → Fin N → Prop) (d : ℕ)
    (z : ℂ) : ℂ :=
  let E := Finset.univ.filter (fun e : Fin N × Fin N => A e.1 e.2)
  (∑ e ∈ E, green (removeVertices A {e.1}) d z e.2 e.2) / ((N : ℂ) * d)

def omegaPrime {N : ℕ} (A : Fin N → Fin N → Prop) (o : Fin N)
    (d ω ℓ R : ℕ) (δ : ℝ) (z m : ℂ) : Prop :=
  let r := 2 * ℓ + 1
  let T := ball A ℓ o
  let μ := (Finset.univ.filter (fun e : Fin N × Fin N =>
    e.1 ∈ T ∧ e.2 ∉ T ∧ A e.1 e.2)).card
  let s := Real.sqrt ((d : ℝ) - 1)
  let q := ‖m‖ / s
  let md := mKesten d m
  let Δ := cavityAverage A d z - m
  let scale := (Real.log N) ^ (1 / 2 + δ) * ‖m‖ /
    Real.sqrt ((d : ℝ) * ((d : ℝ) - 1) ^ ℓ)
  let neighbours := Finset.univ.filter (fun x => A o x)
  barOmega A d ω R δ ∧
  ‖green A d z o o - localized A d z m r o o -
    md ^ 2 * m ^ (2 * ℓ) * μ / ((d : ℂ) - 1) ^ (ℓ + 1) * Δ‖ ≤
    2 ^ (2 * ω + 40) * ‖m‖ * q ^ (r + 1) ∧
  (∀ x : Fin N, x ≠ o →
    ‖green A d z o x - localized A d z m r o x‖ ≤
      ((ω : ℝ) + 1) * 2 ^ (2 * ω + 44) * ‖m‖ * q ^ (r + 1)) ∧
  (ballExcess A R o = 0 →
    ‖green A d z o o - md - md ^ 2 * m ^ (2 * ℓ) * d / ((d : ℂ) - 1) * Δ‖ ≤
      4 * scale * q ^ r ∧
    ‖(∑ x ∈ neighbours, green A d z o x) / (d : ℂ) + md * m / (s : ℂ) +
      md ^ 2 * m ^ (2 * ℓ - 1) * (1 + m ^ 2) / (s : ℂ) * Δ‖ ≤
      16 * scale * q ^ (r + 1))

-- Proposition 16.4. The printed vertex 1 is the zero-indexed label o.
-- The auxiliary values ω' and M of (choosep2) do not occur in these events.
def claim_1 : Prop :=
  ∀ (α : ℝ) (ω d : ℕ) (δ κ : ℝ), parameters α ω d δ κ →
    ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∀ ℓ : ℕ, admissible16 N d ℓ α →
        ∀ z m : ℂ, domainStar N d α z → semicircle z m →
          ∀ o : Fin N, o.val = 0 →
            let R := largeRadius N d κ
            let graphs := regularGraphs N d
            let bad := graphs.filter (fun A =>
              omega A d ω ℓ R δ z m ∧ ¬ omegaPrime A o d ω ℓ R δ z m)
            (bad.card : ℝ) / (graphs.card : ℝ) ≤ ε * (N : ℝ) ^ (-(ω : ℝ) + δ)

end Audit.A11319s46
