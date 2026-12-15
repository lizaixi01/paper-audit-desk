import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3491s2

noncomputable def fourierT {G : Type*} [AddCommGroup G] [Fintype G] (f : G → ℂ) (γ : AddChar G ℂ) : ℂ :=
  ∑ x : G, f x * γ x

noncomputable def norm1C {G : Type*} [AddCommGroup G] [Fintype G] (f : G → ℂ) : ℝ :=
  ∑ x : G, ‖f x‖

noncomputable def normPC {G : Type*} [AddCommGroup G] [Fintype G] (r : ℝ) (f : G → ℂ) : ℝ :=
  (∑ x : G, ‖f x‖ ^ r) ^ r⁻¹

noncomputable def indSetC {G : Type*} (B : Set G) (x : G) : ℂ :=
  @ite ℂ (x ∈ B) (Classical.propDecidable (x ∈ B)) 1 0

noncomputable def indSetR {G : Type*} [AddCommGroup G] [Fintype G] (Γ : Set (AddChar G ℂ)) (γ : AddChar G ℂ) : ℝ :=
  @ite ℝ (γ ∈ Γ) (Classical.propDecidable (γ ∈ Γ)) 1 0

noncomputable def spectrumS {G : Type*} [AddCommGroup G] [Fintype G] (η : ℝ) (f : G → ℂ) : Set (AddChar G ℂ) :=
  {γ | η * norm1C f ≤ ‖fourierT f γ‖}

noncomputable def norm1R {G : Type*} [AddCommGroup G] [Fintype G] [Fintype (AddChar G ℂ)] (ω : AddChar G ℂ → ℝ) : ℝ :=
  ∑ γ : AddChar G ℂ, ‖ω γ‖

noncomputable def energyE {G : Type*} [AddCommGroup G] [Fintype G] [Fintype (AddChar G ℂ)] (m : ℕ) (ω : AddChar G ℂ → ℝ) (Γ : Set (AddChar G ℂ)) : ℝ :=
  ∑ t₁ : Fin m → AddChar G ℂ, ∑ t₂ : Fin m → AddChar G ℂ,
    (∏ i : Fin m, ω (t₁ i)) * (∏ j : Fin m, ω (t₂ j)) *
      indSetR Γ ((∏ i : Fin m, t₁ i) / (∏ j : Fin m, t₂ j))

def claim_1 : Prop :=
  ∀ (G : Type*) [AddCommGroup G] [Fintype G] [Fintype (AddChar G ℂ)],
    ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1 →
    ∀ η : ℝ, 0 ≤ η → η ≤ 1 →
    ∀ B : Set G,
    ∀ f : G → ℂ, (∀ x : G, x ∉ B → f x = 0) →
    ∀ ω : AddChar G ℂ → ℝ, (∀ γ : AddChar G ℂ, 0 ≤ ω γ) →
    ∀ m : ℕ, 1 ≤ m →
      (norm1R ω) ^ (2 * m) *
        ((η * norm1C f / (normPC ((2 * (m : ℝ)) / (2 * (m : ℝ) - 1)) f * (Nat.card B : ℝ) ^ (1 / (2 * (m : ℝ))))) ^ (2 * m) - ε)
        ≤ energyE m ω (spectrumS ε (indSetC B))

end Audit.A3491s2
