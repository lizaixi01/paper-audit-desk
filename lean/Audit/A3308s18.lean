import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3308s18

def claim_1 : Prop :=
  ∀ (m n : ℕ), 0 < m → 0 < n →
    ∀ lam : Fin m → Fin n → ℝ, (∀ i j, 0 < lam i j) →
      ∀ alp : Fin m → ℝ, ∀ bet : Fin n → ℝ,
        (∀ i, alp i = Finset.univ.sum (fun j => lam i j)) →
        (∀ j, bet j = Finset.univ.sum (fun i => lam i j)) →
        1 < (Finset.univ.prod (fun i => (alp i) ^ (alp i)) *
          Finset.univ.prod (fun j => (bet j) ^ (bet j))) /
          ((Finset.univ.prod (fun i => Finset.univ.prod (fun j => (lam i j) ^ (lam i j)))) ^ 2)

end Audit.A3308s18
