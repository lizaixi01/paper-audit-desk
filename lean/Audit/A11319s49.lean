import Mathlib.Analysis.SpecialFunctions.Pow.Real

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A11319s49

def upperDisk167 : Set ℂ :=
  {w | 0 < w.im ∧ ‖w‖ < 1}

def lambdaTilde167 (d ℓ : ℕ) (ε : ℝ) : Set ℂ :=
  {w | w ∈ upperDisk167 ∧
    ε ≤ ‖(1 : ℂ) - (((d : ℂ) - 2) / ((d : ℂ) - 1)) * w ^ (2 * ℓ + 1) *
      (w / (1 - w ^ 2 / ((d : ℂ) - 1)))‖}

def domainTilde167 (ε : ℝ) : Set ℂ :=
  upperDisk167 \ {w | ∃ θ r : ℝ, |θ| ≤ ε ∧ 1 - ε ≤ r ∧ r < 1 ∧
    w = Complex.exp ((θ : ℂ) * Complex.I) * (r : ℂ)}

def sectors167 (d ℓ : ℕ) (ε : ℝ) : Set ℂ :=
  {w | ∃ θ r : ℝ, 0 < θ ∧ θ ≤ ε ∧ 1 - ε ≤ r ∧ r < 1 ∧
    w = Complex.exp ((θ : ℂ) * Complex.I) * (r : ℂ)} ∪
  {w | ∃ θ r : ℝ, -ε ≤ θ ∧ θ < 0 ∧ 1 - ε ≤ r ∧ r < 1 ∧
    w = Complex.exp ((Real.pi : ℂ) * Complex.I) *
      Complex.exp ((θ : ℂ) * Complex.I) * (r : ℂ)} ∪
  {w | ∃ k : ℕ, 1 ≤ k ∧ k ≤ ℓ ∧ ∃ θ r : ℝ,
    |θ| ≤ 2 * Real.pi / ((d : ℝ) * ((ℓ : ℝ) + 1)) ∧ 0 < r ∧ r < 1 ∧
    w = Complex.exp ((k : ℂ) * (Real.pi : ℂ) * Complex.I / ((ℓ : ℂ) + 1)) *
      Complex.exp ((θ : ℂ) * Complex.I) * (r : ℂ)}

def ray167 (θ : ℝ) : Set ℂ :=
  {w | ∃ r : ℝ, 0 < r ∧ r < 1 ∧ w = Complex.exp ((θ : ℂ) * Complex.I) * (r : ℂ)}

def claim_1 : Prop :=
  ∀ (α : ℝ) (ω d : ℕ) (δ κ : ℝ),
    4 < α → 8 ≤ ω → 0 < δ → δ < 1 / (ω : ℝ) →
    0 < κ → κ < δ / (2 * (ω : ℝ) + 2) →
    ((ω : ℝ) + 1) * 2 ^ (2 * ω + 45) ≤ Real.sqrt ((d : ℝ) - 1) →
    ∃ N₀ : ℕ, 3 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N → Even (N * d) →
      let L := ⌈α * (Real.log (Real.log (N : ℝ)) / Real.log ((d : ℝ) - 1))⌉₊
      let ε := fun ℓ : ℕ =>
        Real.log (N : ℝ) ^ ((1 : ℝ) / 2 + 2 * δ) /
          ((d : ℝ) - 1) ^ (((ℓ : ℝ) + 1) / 2)
      (∀ ℓ : ℕ, L ≤ ℓ → ℓ ≤ 2 * L →
        upperDisk167 \ lambdaTilde167 d ℓ (ε ℓ) ⊆ sectors167 d ℓ (ε ℓ)) ∧
      (∀ θ₀ : ℝ, 0 < θ₀ → θ₀ < Real.pi →
        ∃ ℓ : ℕ, L ≤ ℓ ∧ ℓ ≤ 2 * L ∧
          domainTilde167 (ε ℓ) ∩ ray167 θ₀ ⊆ lambdaTilde167 d ℓ (ε ℓ))

end Audit.A11319s49
