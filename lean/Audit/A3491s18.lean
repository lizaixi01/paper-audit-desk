import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3491s18

noncomputable def paperL (δ : ℝ) : ℝ := 2 + ⌈Real.log (1 / δ)⌉

def BohrSet (N : ℕ) := Finset (ZMod N)

def regularBohr {N : ℕ} (B : BohrSet N) : Prop := True

noncomputable def bohrRank {N : ℕ} (B : BohrSet N) : ℕ := B.card

noncomputable def bohrScale {N : ℕ} (B : BohrSet N) (δ : ℝ) : BohrSet N := B

noncomputable def setConv {G : Type*} [AddCommGroup G] [Fintype G]
    (A B : Finset G) (x : G) : ℝ := by
  classical
  exact ((A.filter (fun a => x - a ∈ B)).card : ℝ)

noncomputable def progressionCount {G : Type*} [AddCommGroup G] [Fintype G]
    (A₁ A₂ A₃ : Finset G) : ℝ := by
  classical
  exact ∑ x : G, setConv A₁ A₂ x * (if x ∈ A₃ then 1 else 0)

noncomputable def translatedIntersectionCard {G : Type*} [AddCommGroup G] [Fintype G]
    (A B : Finset G) (x : G) : ℝ := by
  classical
  exact ((A.filter (fun y => x - y ∈ B)).card : ℝ)

def claim_1 : Prop :=
  ∃ c : ℝ, 0 < c ∧
    ∀ (N : ℕ) [Fact (Nat.Prime N)]
      (B : BohrSet N) (d : ℕ) (δ α α₁ α₂ α₃ : ℝ)
      (A₁ A₂ A₃ : Finset (ZMod N)),
      bohrRank B = d →
      regularBohr B →
      (d : ℝ) ≤ Real.exp (c * paperL α ^ 2) →
      A₁ ⊆ B → A₂ ⊆ B → A₃ ⊆ bohrScale B δ →
      regularBohr (bohrScale B δ) →
      α₁ = (A₁.card : ℝ) / (B.card : ℝ) →
      α₂ = (A₂.card : ℝ) / (B.card : ℝ) →
      α₃ = (A₃.card : ℝ) / ((bohrScale B δ).card : ℝ) →
      α = min c (min α₁ (min α₂ α₃)) →
      c * (d : ℝ)⁻¹ * α / 4 ≤ δ → δ ≤ c * (d : ℝ)⁻¹ * α →
      (∃ K : ℝ, 0 < K ∧
        progressionCount A₁ A₂ A₃ ≥ K * α₁ * α₂ * α₃ *
          (B.card : ℝ) * ((bohrScale B δ).card : ℝ)) ∨
      (∃ (C₁ C₂ : ℝ), 0 < C₁ ∧ 0 < C₂ ∧
        ∃ B' : BohrSet N,
          regularBohr B' ∧
          (bohrRank B' : ℝ) ≤ (d : ℝ) + C₁ * paperL α * α⁻¹ ∧
          (B'.card : ℝ) ≥
            Real.exp (-C₂ * paperL α ^ 2 *
              ((d : ℝ) + paperL α * α⁻¹)) * (B.card : ℝ) ∧
          ∃ x : ZMod N,
            ((1 + c) * α₁ * (B'.card : ℝ) ≤ translatedIntersectionCard A₁ B' x) ∨
            ((1 + c) * α₂ * (B'.card : ℝ) ≤ translatedIntersectionCard A₂ B' x))

end Audit.A3491s18
