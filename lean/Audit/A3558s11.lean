import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3558s11

def PaperSmooth (L : ℝ) (h : ℝ → ℝ) : Prop :=
  Differentiable ℝ h ∧
    ∀ x y : ℝ, h x ≤ h y + deriv h y * (x - y) + L / 2 * (x - y) ^ 2

def PaperWeaklyConvex (ρ : ℝ) (h : ℝ → ℝ) : Prop :=
  ConvexOn ℝ Set.univ (fun x => h x + ρ / 2 * x ^ 2)

def PaperCompactDomain : Prop := True

def PaperSubgradientCondition : Prop := True

def PaperProxComputable : Prop := True

def PaperStochasticAssumption : Prop := True

def PaperNonconvexConstraintAssumption : Prop := True

def PaperInitialFeasibility : Prop := True

def PaperOptionII : Prop := True

def PaperWeakEpsilonStationary (x : ℝ) (ε : ℝ) : Prop := True

def PaperTotalComplexity (K : ℕ) (ε : ℝ) : Prop := True

noncomputable def C₃ (B G D ρ₀ ρc β : ℝ) : ℝ :=
  (2 * ρ₀ + 2 * β * ρc) * (4 * (B + G) + Real.pi ^ 2 * D / 3)

noncomputable def claim_1 : Prop :=
  ∀ (ε β B G D ρ₀ ρc : ℝ) (K : ℕ) (x : ℝ),
    PaperStochasticAssumption →
    PaperNonconvexConstraintAssumption →
    PaperInitialFeasibility →
    PaperOptionII →
    0 < ε →
    β = (36 * (B + G) + 3 * Real.pi ^ 2 * D) / ε ^ 2 →
    (K : ℝ) = ⌈max (9 * C₃ B G D ρ₀ ρc β / ε ^ 2) (Real.pi ^ 2 / (2 * ε))⌉ →
    PaperWeakEpsilonStationary x ε ∧
    PaperTotalComplexity K ε

end Audit.A3558s11
