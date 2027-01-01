import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10236s53

structure ThreeModelSelections (p : ℕ) where
  sis : Finset (Fin p)
  lasso : Finset (Fin p)
  isis : Finset (Fin p)

def allThreeSelect (p : ℕ) (m : ℕ) (s : ThreeModelSelections p) : Prop :=
  s.sis.card = m ∧ s.lasso.card = m ∧ s.isis.card = m

noncomputable def simulatedExampleOneParameter (p n : ℕ) (rho : ℝ) : Prop :=
  (p = 100 ∨ p = 1000) ∧
    (n = 20 ∨ n = 50 ∨ n = 70) ∧
      (rho = 0 ∨ rho = (1 : ℝ) / 10 ∨ rho = (1 : ℝ) / 2 ∨ rho = (9 : ℝ) / 10)

noncomputable def claim_1 : Prop :=
  ∀ (p n : ℕ) (rho : ℝ),
    simulatedExampleOneParameter p n rho →
      ∃ selections : ThreeModelSelections p,
        allThreeSelect p (n - 1) selections

end Audit.A10236s53
