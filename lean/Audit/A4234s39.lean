import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4234s39

/-- A symmetric probability distribution on a finite group G whose support contains A. -/
def IsSymProbDistOn {G : Type*} [Group G] [Fintype G] (A : Set G) (ψ : G → ℝ) : Prop :=
  (∀ g : G, 0 ≤ ψ g) ∧
  (∑ g : G, ψ g = 1) ∧
  (∀ g : G, ψ g = ψ g⁻¹) ∧
  (∀ g : G, g ∈ A → ψ g ≠ 0)

/-- `η` is the minimum value of `ψ` on `A ∪ A⁻¹`. -/
def IsSymMin {G : Type*} [Group G] (A : Set G) (ψ : G → ℝ) (η : ℝ) : Prop :=
  (∀ g : G, g ∈ A ∨ g⁻¹ ∈ A → η ≤ ψ g) ∧
  (∃ g : G, (g ∈ A ∨ g⁻¹ ∈ A) ∧ ψ g = η)

/-- Transition matrix T_ψ(G, A) with entry ψ(y⁻¹ * x) at (x, y). -/
def transitionMatrix {G : Type*} [Group G] (ψ : G → ℝ) : Matrix G G ℝ :=
  fun x y => ψ (y⁻¹ * x)

/-- Every eigenvalue of `T_ψ` on the subspace orthogonal to the constant vector is at most `B`. -/
def SecondEigenvalueLe {G : Type*} [Group G] [Fintype G] (ψ : G → ℝ) (B : ℝ) : Prop :=
  ∀ (μ : ℝ) (v : G → ℝ), v ≠ 0 → (∑ x : G, v x = 0) →
    (transitionMatrix ψ).mulVec v = μ • v → μ ≤ B

/-- Corollary 6.1 of arXiv:math/0509024v4:
Let p be a prime, A a set of generators of G = SL_2(Z/pZ), ψ a symmetric probability
distribution on G whose support contains A, and η = min_{g ∈ A ∪ A⁻¹} ψ(g).
Then the second largest eigenvalue of T_ψ(G, A) is at most 1 - C / (η (log p)^(2c)),
where c and C > 0 are absolute constants. -/
def claim_1 : Prop :=
  ∃ c C : ℝ, 0 < C ∧
    ∀ (p : ℕ) [NeZero p], Nat.Prime p →
      ∀ (A : Set (Matrix.SpecialLinearGroup (Fin 2) (ZMod p))),
        Subgroup.closure A = ⊤ →
        ∀ (ψ : Matrix.SpecialLinearGroup (Fin 2) (ZMod p) → ℝ),
          IsSymProbDistOn A ψ →
          ∀ (η : ℝ), IsSymMin A ψ η →
            SecondEigenvalueLe ψ (1 - C / (η * (Real.log (p : ℝ)) ^ (2 * c)))

end Audit.A4234s39
