import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A11319s26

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

def claim_1 : Prop :=
  ∀ (α : ℝ) (ω d : ℕ) (δ κ : ℝ), parameters α ω d δ κ →
    ((ω : ℝ) + 1) ^ 2 * 2 ^ (2 * ω + 10) ≤ Real.sqrt ((d : ℝ) - 1) →
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even (N * d) →
      ∀ ℓ : ℕ, ellBase N d α ≤ ℓ → ℓ ≤ 2 * ellBase N d α →
      ∀ z m : ℂ, semicircle z m →
      ∀ (A : Fin N → Fin N → Prop) (o : Fin N),
        barOmega A d ω (largeRadius N d κ) δ →
        let r := 2 * ℓ + 1
        let T := ball A ℓ o
        let err := ‖m‖ * (‖m‖ / Real.sqrt ((d : ℝ) - 1)) ^ r
        (∀ i j : Fin N, ‖green A d z i j - localized A d z m r i j‖ ≤ err) →
        ∀ U : Finset (Fin N), U ⊆ T → U.card ≤ 2 * ω + 2 →
          let D := removeVertices A U
          ∀ i j : Fin N, i ∉ U → j ∉ U →
            ‖green D d z i j - localized D d z m r i j‖ ≤ 3 * err / 2

end Audit.A11319s26
