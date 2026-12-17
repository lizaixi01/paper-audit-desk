import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4033s33

def johnsonGraph (M : Finset ℕ) (s : ℕ) : SimpleGraph {A : Finset ℕ // A ∈ M.powersetCard s} :=
  SimpleGraph.fromRel (fun u v => (symmDiff u.val v.val).card = 2)

def claim_1 : Prop :=
  ∀ (M : Finset ℕ) (s : ℕ), s ≤ M.card → (johnsonGraph M s).IsHamiltonian

end Audit.A4033s33
