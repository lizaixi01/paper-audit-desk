import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3816s81

open scoped BigOperators

def blockProduct {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ)
    (L : List (ℕ × ℕ)) : Matrix (Fin n) (Fin n) ℂ :=
  (L.map (fun mn => A^mn.1 * B^mn.2)).prod
def claim_1 : Prop :=
  ∀ (n : ℕ) (A B : Matrix (Fin n) (Fin n) ℂ),
    A*B=B*A → ∀ L : List (ℕ × ℕ),
      blockProduct A B L = A^(L.map Prod.fst).sum * B^(L.map Prod.snd).sum

end Audit.A3816s81
