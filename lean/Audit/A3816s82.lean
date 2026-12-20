import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3816s82

open scoped BigOperators

def wordValue {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) (L : List Bool) :=
  (L.map (fun b => if b then B else A)).prod
def blocksValue {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) (L : List (ℕ × ℕ)) :=
  (L.map (fun k => A^k.1*B^k.2)).prod
def claim_1 : Prop :=
  ∀ (n : ℕ) (A B X : Matrix (Fin n) (Fin n) ℂ),
    (∃ w, wordValue A B w = X) ↔ (∃ blocks, blocksValue A B blocks = X)

end Audit.A3816s82
