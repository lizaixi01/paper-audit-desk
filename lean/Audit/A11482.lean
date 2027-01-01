import Mathlib.Data.EReal.Operations
import Mathlib.Order.CompleteLattice.Basic

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A11482

-- Theorem 4.1, L860–867. Line numbers use the PDF text with its file header.
-- [REPAIR] SAFE_GENERALIZATION (L353–365, L773–787). Index the restricted
-- game by distributions in Γ and all admissible randomized acts in Z.
-- L p z is the already defined expected loss, not a loss at a sample point.
-- Prove the result for every such table, without needing convexity of Γ or
-- any particular realization by a basic game. Both infinities are allowed.
variable {Γ Z : Type}

-- Equations (10), (12) and (41) explicitly allow the infimum over Z.
noncomputable def gameEntropy (L : Γ → Z → EReal) (p : Γ) : EReal :=
  ⨅ z, L p z

-- The inner supremum in (39).
noncomputable def gameRisk (L : Γ → Z → EReal) (z : Z) : EReal :=
  ⨆ p, L p z

-- [REPAIR] Bayes in this table model (L364–367, L408–416, L442–447, L833–837).
-- In (11) the reference act has finite expected loss by Definition 4.1.
-- Its loss is integrable, so the expected difference is the difference
-- of the two expectations even when the competing loss has infinite mean.
-- No difference of like infinities is used. The proof also establishes
-- attainment of finite entropy, the criterion of Proposition 3.1(ii).
def claim_1 : Prop :=
  ∀ (Γ Z : Type) (L : Γ → Z → EReal) (p₀ : Γ) (z₀ : Z),
    L p₀ z₀ ≠ ⊥ → L p₀ z₀ ≠ ⊤ →
    (∀ z, L p₀ z₀ ≤ L p₀ z) → (∀ p, L p z₀ ≤ L p₀ z₀) →
      (L p₀ z₀ ≠ ⊥ ∧ L p₀ z₀ ≠ ⊤ ∧
        (⨆ p, gameEntropy L p) = L p₀ z₀ ∧ (⨅ z, gameRisk L z) = L p₀ z₀) ∧
      (∀ z, 0 ≤ L p₀ z - L p₀ z₀) ∧
      gameEntropy L p₀ = L p₀ z₀ ∧
      (∀ p, gameEntropy L p ≤ gameEntropy L p₀) ∧
      gameRisk L z₀ = ⨅ z, gameRisk L z

theorem prove_claim_1 : claim_1 := by
  intro Γ Z L p₀ z₀ hbot htop hz hp
  have hEnt (p : Γ) : gameEntropy L p ≤ L p₀ z₀ :=
    (iInf_le (L p) z₀).trans (hp p)
  have hRisk (z : Z) : L p₀ z₀ ≤ gameRisk L z :=
    (hz z).trans (le_iSup (fun p => L p z) p₀)
  have e₀ : gameEntropy L p₀ = L p₀ z₀ :=
    le_antisymm (hEnt p₀) (le_iInf hz)
  have r₀ : gameRisk L z₀ = L p₀ z₀ :=
    le_antisymm (iSup_le hp) (hRisk z₀)
  have lower : (⨆ p, gameEntropy L p) = L p₀ z₀ :=
    le_antisymm (iSup_le hEnt) (e₀.symm.le.trans (le_iSup (gameEntropy L) p₀))
  have upper : (⨅ z, gameRisk L z) = L p₀ z₀ :=
    le_antisymm ((iInf_le (gameRisk L) z₀).trans r₀.le) (le_iInf hRisk)
  have bayes (z : Z) : 0 ≤ L p₀ z - L p₀ z₀ :=
    (EReal.sub_nonneg (x := L p₀ z) (y := L p₀ z₀) (Or.inr htop) (Or.inr hbot)).2 (hz z)
  exact ⟨⟨hbot, htop, lower, upper⟩, bayes, e₀,
    fun p => (hEnt p).trans e₀.symm.le, r₀.trans upper.symm⟩

end Audit.A11482
