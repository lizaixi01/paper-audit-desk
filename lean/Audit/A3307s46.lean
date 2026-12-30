import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3307s46

open Classical in
def IsTwoSidedFolner (G : Type) [Group G] [Countable G] (Φ : ℕ → Finset G) : Prop :=
  (∀ N : ℕ, (Φ N).Nonempty) ∧
  ∀ g : G,
    Filter.Tendsto
      (fun N : ℕ =>
        ((((Φ N).image (fun x => x * g) \ Φ N) ∪
          (Φ N \ (Φ N).image (fun x => x * g))).card : ℝ) / ((Φ N).card : ℝ))
      Filter.atTop (nhds (0 : ℝ)) ∧
    Filter.Tendsto
      (fun N : ℕ =>
        (((Φ N \ (Φ N).image (fun x => g * x)) ∪
          ((Φ N).image (fun x => g * x) \ Φ N)).card : ℝ) / ((Φ N).card : ℝ))
      Filter.atTop (nhds (0 : ℝ))

noncomputable def besNorm (G : Type) (Φ : ℕ → Finset G) (f : G → ℂ) : ENNReal :=
  (Filter.limsup
    (fun N : ℕ => ENNReal.ofReal ((1 / ((Φ N).card : ℝ)) * (∑ g ∈ Φ N, ‖f g‖ ^ 2)))
    Filter.atTop) ^ (1 / 2 : ℝ)

def InL2 (G : Type) (Φ : ℕ → Finset G) (f : G → ℂ) : Prop :=
  besNorm G Φ f < ⊤

def IsMatrixCoefficient (G : Type) [Group G] [Countable G] (a : G → ℂ) : Prop :=
  ∃ n : ℕ, 0 < n ∧
    ∃ (M : G →* unitary (Matrix (Fin n) (Fin n) ℂ)) (v w : Fin n → ℂ),
      ∀ g : G, a g = ∑ i : Fin n, v i * star (∑ j : Fin n, (M g).1 i j * w j)

def IsBesicovitchAlmostPeriodic (G : Type) [Group G] [Countable G]
    (Φ : ℕ → Finset G) (f : G → ℂ) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ a : G → ℂ, IsMatrixCoefficient G a ∧ besNorm G Φ (fun g => f g - a g) < ENNReal.ofReal ε

def InBesPerp (G : Type) [Group G] [Countable G]
    (Φ : ℕ → Finset G) (f : G → ℂ) : Prop :=
  InL2 G Φ f ∧
  ∀ a : G → ℂ, IsMatrixCoefficient G a →
    Filter.Tendsto
      (fun N : ℕ => (1 / ((Φ N).card : ℂ)) * (∑ g ∈ Φ N, f g * a g))
      Filter.atTop (nhds (0 : ℂ))

def claim_1 : Prop :=
  ∀ (G : Type) [Group G] [Countable G] (Φ : ℕ → Finset G),
    IsTwoSidedFolner G Φ →
    ∀ f : G → ℂ,
      InL2 G Φ f →
      ∃ Ψ : ℕ → Finset G,
        (∃ φ : ℕ → ℕ, StrictMono φ ∧ Ψ = Φ ∘ φ) ∧
        ∃ f_bes : G → ℂ,
          InL2 G Ψ f_bes ∧
          IsBesicovitchAlmostPeriodic G Ψ f_bes ∧
          InBesPerp G Ψ (fun g => f g - f_bes g) ∧
          ∀ a b : ℝ,
            (∀ g : G, ∃ x : ℝ, a ≤ x ∧ x ≤ b ∧ f g = (x : ℂ)) →
            (∀ g : G, ∃ x : ℝ, a ≤ x ∧ x ≤ b ∧ f_bes g = (x : ℂ))

end Audit.A3307s46
