import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A11319s45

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

def omegaPlus {N : ℕ} (A : Fin N → Fin N → Prop) (o : Fin N)
    (d ω ℓ R : ℕ) (δ : ℝ) (z m : ℂ) : Prop :=
  let T := ball A ℓ o
  let D := removeVertices A T
  let r := 2 * ℓ + 1
  barOmega A d ω R δ ∧
    ∀ i j : Fin N, i ∉ T → j ∉ T →
      ‖green D d z i j - localized D d z m r i j‖ ≤
        2 ^ 10 * ‖m‖ * (‖m‖ / Real.sqrt ((d : ℝ) - 1)) ^ r

noncomputable def boundary {N : ℕ} (A : Fin N → Fin N → Prop) (T : Finset (Fin N)) :
    Finset (Fin N × Fin N) :=
  Finset.univ.filter (fun e => e.1 ∈ T ∧ e.2 ∉ T ∧ A e.1 e.2)

noncomputable def orientedEdges {N : ℕ} (D : Fin N → Fin N → Prop) :
    Finset (Fin N × Fin N) :=
  Finset.univ.filter (fun e => D e.1 e.2)

def Draw {N : ℕ} (E : Finset (Fin N × Fin N)) := ↥E → Fin N × Fin N

noncomputable def samples {N : ℕ} (A : Fin N → Fin N → Prop) (T : Finset (Fin N)) :
    Finset (Draw (boundary A T)) :=
  (Finset.univ : Finset (↥(boundary A T) → Fin N × Fin N)).filter
    (fun S => ∀ i, S i ∈ orientedEdges (removeVertices A T))

def matchesEdge {N : ℕ} (e : Fin N × Fin N) (u v : Fin N) : Prop :=
  (u = e.1 ∧ v = e.2) ∨ (u = e.2 ∧ v = e.1)

def endsOf {N : ℕ} (e f : Fin N × Fin N) : Finset (Fin N) :=
  {e.1, e.2, f.1, f.2}

noncomputable def switchable {N : ℕ} (A : Fin N → Fin N → Prop)
    (E : Finset (Fin N × Fin N)) (S : Draw E) : Finset ↥E :=
  Finset.univ.filter (fun i : ↥E =>
    let U := endsOf i.val (S i)
    U.card = 4 ∧
    (∀ u ∈ U, ∀ v ∈ U, A u v ↔ matchesEdge i.val u v ∨ matchesEdge (S i) u v) ∧
    ∀ j : ↥E, j ≠ i → (U ∩ endsOf j.val (S j)).card ≤ 1)

def switched {N : ℕ} (A : Fin N → Fin N → Prop)
    (E : Finset (Fin N × Fin N)) (S : Draw E) (u v : Fin N) : Prop :=
  let W := switchable A E S
  (A u v ∧ ¬ ∃ i ∈ W, matchesEdge i.val u v ∨ matchesEdge (S i) u v) ∨
    ∃ i ∈ W, matchesEdge (i.val.1, (S i).2) u v ∨ matchesEdge (i.val.2, (S i).1) u v

-- Section 16 explicitly recalls the parameter convention in Section 3.
def admissible16 (N d ℓ : ℕ) (α : ℝ) : Prop :=
  d < N ∧ Even (N * d) ∧ ellBase N d α ≤ ℓ ∧ ℓ ≤ 2 * ellBase N d α

noncomputable def omegaPrimeCount (N : ℕ) : ℕ := ⌊Real.log N⌋₊

noncomputable def cellScale16 (N d ℓ : ℕ) (δ : ℝ) : ℝ :=
  ((d : ℝ) - 1) ^ (9 * ℓ) * (Real.log N) ^ δ

def domainStar (N d : ℕ) (α : ℝ) (z : ℂ) : Prop :=
  0 < z.im ∧ ‖z‖ ≤ 2 * (d : ℝ) ∧
  (Real.log N) ^ (48 * α + 1) / N ≤ z.im ∧
  (Real.log N) ^ (-α / 2 + 1) ≤ ‖z - 2‖ ∧
  (Real.log N) ^ (-α / 2 + 1) ≤ ‖z + 2‖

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

-- The largest witness for Proposition 16.3 depends on the input, never on ε.
noncomputable def maximalGood {N : ℕ} (A : Fin N → Fin N → Prop) (o : Fin N)
    (d ω ℓ R : ℕ) (δ : ℝ) (z m : ℂ) : Finset (Draw (boundary A (ball A ℓ o))) :=
  let T := ball A ℓ o
  (samples A T).filter (fun S =>
    let B := switched A (boundary A T) S
    barOmega B d ω R δ → omegaPrime B o d ω ℓ R δ z m)

def claim_1 : Prop :=
  ∀ (α : ℝ) (ω d : ℕ) (δ : ℝ), ∃ n₀ : ℕ,
    ∀ κ : ℝ, parameters α ω d δ κ →
      -- The sampling space exists from a common starting size (Section 7).
      (∀ N ℓ : ℕ, n₀ ≤ N → admissible16 N d ℓ α →
        ∀ z m : ℂ, domainStar N d α z → semicircle z m →
          ∀ (A : Fin N → Fin N → Prop) (o : Fin N),
            let R := largeRadius N d κ
            let T := ball A ℓ o
            let E := boundary A T
            let U := samples A T
            let F' := maximalGood A o d ω ℓ R δ z m
            omegaPlus A o d ω ℓ R δ z m →
              U.Nonempty ∧ F' ⊆ U ∧
              ∀ S ∈ F', barOmega (switched A E S) d ω R δ →
                omegaPrime (switched A E S) o d ω ℓ R δ z m) ∧
      -- Little-o is a limit with the constants in Section 3 fixed.
      (∀ ε : ℝ, 0 < ε → ∃ n : ℕ, n₀ ≤ n ∧
        ∀ N ℓ : ℕ, n ≤ N → admissible16 N d ℓ α →
          ∀ z m : ℂ, domainStar N d α z → semicircle z m →
            ∀ (A : Fin N → Fin N → Prop) (o : Fin N),
              let R := largeRadius N d κ
              let U := samples A (ball A ℓ o)
              let F' := maximalGood A o d ω ℓ R δ z m
              omegaPlus A o d ω ℓ R δ z m →
                1 - (F'.card : ℝ) / U.card ≤ ε * (N : ℝ) ^ (-(ω : ℝ) + δ))

end Audit.A11319s45
