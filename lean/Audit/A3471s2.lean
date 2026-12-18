import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3471s2

open MeasureTheory Set Filter Topology
open scoped BigOperators Classical

abbrev Feature (d : ℕ) := EuclideanSpace ℝ (Fin d)
abbrev Distribution (d : ℕ) := Measure (Feature d × ℝ)

noncomputable def conditionalLoss (φ : ℝ → ℝ) (η α : ℝ) : ℝ :=
  η * φ α + (1-η) * φ (-α)

noncomputable def bestConditional (φ : ℝ → ℝ) (η : ℝ) : ℝ :=
  sInf (Set.range (conditionalLoss φ η))

noncomputable def oppositeConditional (φ : ℝ → ℝ) (η : ℝ) : ℝ :=
  sInf (conditionalLoss φ η '' {α : ℝ | α * (2*η-1) ≤ 0})

def calibrated (φ : ℝ → ℝ) : Prop :=
  ∀ η ∈ Set.Icc (0:ℝ) 1, η ≠ 1/2 → bestConditional φ η < oppositeConditional φ η

noncomputable def calibrationGap (φ : ℝ → ℝ) (θ : ℝ) : ℝ :=
  oppositeConditional φ ((1+θ)/2) - bestConditional φ ((1+θ)/2)

noncomputable def conjugate (φ : ℝ → ℝ) (v : ℝ) : ℝ :=
  sSup ((fun u => u*v - calibrationGap φ u) '' Set.Icc (0:ℝ) 1)

noncomputable def psi (φ : ℝ → ℝ) (θ : ℝ) : ℝ :=
  sSup ((fun v => θ*v - conjugate φ v) '' Set.univ)

noncomputable def inversePsi (φ : ℝ → ℝ) (t : ℝ) : ℝ :=
  sSup {θ ∈ Set.Icc (0:ℝ) 1 | psi φ θ ≤ t}

def perturbations {d : ℕ} (X : Set (Feature d)) (ε : ℝ) (x : Feature d) : Set (Feature d) :=
  {x' ∈ X | dist x' x ≤ ε}

def boundaryNeighborhood {d : ℕ} (X : Set (Feature d)) (ε : ℝ) (f : Feature d → ℝ) :
    Set (Feature d) :=
  {x ∈ X | ∃ x' ∈ perturbations X ε x, f x * f x' ≤ 0}

def supported {d : ℕ} (X : Set (Feature d)) (P : Distribution d) : Prop :=
  P (X ×ˢ ({(-1 : ℝ),1} : Set ℝ))ᶜ = 0

noncomputable def robustRisk {d : ℕ} (X : Set (Feature d)) (ε : ℝ)
    (P : Distribution d) (f : Feature d → ℝ) : ℝ :=
  P.real {z | ∃ x' ∈ perturbations X ε z.1, f x' * z.2 ≤ 0}

noncomputable def naturalRisk {d : ℕ} (P : Distribution d) (f : Feature d → ℝ) : ℝ :=
  P.real {z | f z.1 * z.2 ≤ 0}

noncomputable def optimalNatural {d : ℕ} (P : Distribution d) : ℝ :=
  sInf {r : ℝ | ∃ f : Feature d → ℝ, Measurable f ∧ r = naturalRisk P f}

noncomputable def boundaryRisk {d : ℕ} (X : Set (Feature d)) (ε : ℝ)
    (P : Distribution d) (f : Feature d → ℝ) : ℝ :=
  P.real {z | z.1 ∈ boundaryNeighborhood X ε f ∧ 0 < f z.1 * z.2}

noncomputable def risk {d : ℕ} (P : Distribution d) (φ : ℝ → ℝ) (f : Feature d → ℝ) : ℝ :=
  ∫ z, φ (f z.1 * z.2) ∂P

noncomputable def optimalRisk {d : ℕ} (P : Distribution d) (φ : ℝ → ℝ) : ℝ :=
  sInf {r : ℝ | ∃ f : Feature d → ℝ,
    Measurable f ∧ Integrable (fun z => φ (f z.1 * z.2)) P ∧ r = risk P φ f}

noncomputable def pointwisePenalty {d : ℕ} (X : Set (Feature d)) (ε : ℝ) (φ : ℝ → ℝ)
    (f : Feature d → ℝ) (lam : ℝ) (x : Feature d) : ℝ :=
  sSup ((fun x' => φ (f x' * f x / lam)) '' perturbations X ε x)

set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  ∀ (d : ℕ) (X : Set (Feature d)) (ε : ℝ), 0 < d → 0 ≤ ε →
    ∀ φ : ℝ → ℝ, (∀ α, 0 ≤ φ α) → 1 ≤ φ 0 → calibrated φ →
    ∀ P : Distribution d, IsProbabilityMeasure P → supported X P →
    ∀ f : Feature d → ℝ, Measurable f →
      MeasurableSet (boundaryNeighborhood X ε f) →
      Integrable (fun z => φ (f z.1 * z.2)) P →
    ∀ lam : ℝ, 0 < lam →
      (∀ x ∈ X, BddAbove ((fun x' => φ (f x' * f x / lam)) '' perturbations X ε x)) →
      Integrable (fun z => pointwisePenalty X ε φ f lam z.1) P →
      let excess := inversePsi φ (risk P φ f - optimalRisk P φ)
      robustRisk X ε P f - optimalNatural P ≤ excess + boundaryRisk X ε P f ∧
      excess + boundaryRisk X ε P f ≤ excess + ∫ z, pointwisePenalty X ε φ f lam z.1 ∂P

end Audit.A3471s2
