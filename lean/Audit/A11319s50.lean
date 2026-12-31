import Mathlib.Analysis.SpecialFunctions.Pow.Real

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A11319s50

def upperDisk168 : Set ℂ :=
  {w | 0 < w.im ∧ ‖w‖ < 1}

def domainTilde168 (ε : ℝ) : Set ℂ :=
  upperDisk168 \ {w | ∃ θ ρ : ℝ, |θ| ≤ ε ∧ 1 - ε ≤ ρ ∧ ρ < 1 ∧
    w = Complex.exp ((θ : ℂ) * Complex.I) * (ρ : ℂ)}

def spectral168 (d : ℕ) (height edge : ℝ) : Set ℂ :=
  {z | 0 < z.im ∧ ‖z‖ ≤ 2 * (d : ℝ) ∧ height ≤ z.im ∧
    edge ≤ ‖z - 2‖ ∧ edge ≤ ‖z + 2‖}

def claim_1 : Prop :=
  ∀ (α : ℝ) (ω d : ℕ) (δ κ : ℝ),
    4 < α → 8 ≤ ω → 0 < δ → δ < 1 / (ω : ℝ) →
    0 < κ → κ < δ / (2 * (ω : ℝ) + 2) →
    ((ω : ℝ) + 1) * 2 ^ (2 * ω + 45) ≤ Real.sqrt ((d : ℝ) - 1) →
    ∀ σ : ℝ, 0 < σ →
      ∃ N₀ : ℕ, 3 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N → Even (N * d) →
        let b := (d : ℝ) - 1
        let t := Real.log (N : ℝ)
        let L := ⌈α * (Real.log t / Real.log b)⌉₊
        let ω' := ⌊t⌋₊
        let φ := fun w : ℂ => -(w + w⁻¹)
        let Dstar := spectral168 d (t ^ (48 * α + 1) / (N : ℝ)) (t ^ (-α / 2 + 1))
        ∀ ℓ : ℕ, L ≤ ℓ → ℓ ≤ 2 * L →
          let r := 2 * ℓ + 1
          let M := b ^ (9 * ℓ) * t ^ δ
          let ε := t ^ ((1 : ℝ) / 2 + 2 * δ) / b ^ (((ℓ : ℝ) + 1) / 2)
          let D := spectral168 d (b ^ (24 * ℓ) * t / (N : ℝ)) (4 * ε)
          (∀ z : ℂ, z ∈ D →
            (∀ K : ℕ, (K = 2 ∨ K = 2 ^ 10) →
              max (((ω : ℝ) + 1) ^ 2 * 2 ^ (2 * ω + 10))
                ((2 : ℝ) ^ 8 * ((ω : ℝ) + 1) * (K : ℝ)) ≤ Real.sqrt b) ∧
            (∀ w : ℂ, w ∈ upperDisk168 → φ w = z →
              let q := ‖w‖ / Real.sqrt b
              let scale := Real.sqrt ((N : ℝ) * z.im) * q ^ (3 * r + 2)
              (ω' : ℝ) ^ 2 * q ^ ℓ < σ ∧ 0 < scale ∧ M < σ * scale)) ∧
          (Dstar ⊆ D ∧ D ⊆ φ '' (domainTilde168 ε))

end Audit.A11319s50
