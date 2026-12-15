import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3307s3

/-- Converges to zero: eventual-epsilon formulation of the limit being 0. -/
def ConvToZero (f : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, ε > 0 → ∃ N₀ : ℕ, ∀ N ≥ N₀, |f N| < ε

/-- Symmetric difference of two finsets. -/
def finSymmDiff {G : Type*} [DecidableEq G] (S T : Finset G) : Finset G :=
  (S \ T) ∪ (T \ S)

/-- A two-sided Følner sequence on a group `G`: a sequence of finite non-empty subsets
such that the symmetric difference with both right and left translates has density zero. -/
def IsTwoSidedFolner {G : Type*} [Group G] [DecidableEq G] (Φ : ℕ → Finset G) : Prop :=
  (∀ N : ℕ, (Φ N).Nonempty) ∧
    ∀ g : G,
      ConvToZero (fun N : ℕ =>
        ((finSymmDiff ((Φ N).image (fun x => x * g)) (Φ N)).card : ℝ) / ((Φ N).card : ℝ)) ∧
      ConvToZero (fun N : ℕ =>
        ((finSymmDiff (Φ N) ((Φ N).image (fun x => g * x))).card : ℝ) / ((Φ N).card : ℝ))

/-- Upper density of a set with respect to a sequence of finite subsets:
the limsup of the densities `|A ∩ Φ_N| / |Φ_N|`, phrased via infimum. -/
noncomputable def upperDensity {G : Type*} (Φ : ℕ → Finset G) (A : Set G) : ℝ :=
  sInf {r : ℝ | ∀ ε : ℝ, ε > 0 → ∃ N₀ : ℕ, ∀ N ≥ N₀,
    ((((↑(Φ N) : Set G) ∩ A).ncard : ℝ) / ((Φ N).card : ℝ)) < r + ε}

def claim_1 : Prop :=
  ∀ (G : Type) (_ : Group G) (_ : DecidableEq G) (_ : Countable G),
    ∀ Φ : ℕ → Finset G,
      IsTwoSidedFolner Φ →
        ∀ A : Set G,
          0 < upperDensity Φ A →
            ∃ B C : Set G,
              B.Infinite ∧ C.Infinite ∧ ∀ b ∈ B, ∀ c ∈ C, b * c ∈ A

end Audit.A3307s3
