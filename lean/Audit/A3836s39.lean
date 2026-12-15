import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3836s39

def claim_1 : Prop :=
  ∀ (q k : ℕ) [Fact (Nat.Prime q)]
    (C : Finset (Fin k → ZMod q)) (c : Fin k → ZMod q),
    c ∈ C →
      ∃ ell : ℕ,
        (∀ r : ℕ,
          (∃ R : Finset (Fin k → ZMod q),
            R ⊆ C ∧ R.card = r ∧
            ∃ a : (Fin k → ZMod q) → ZMod q,
              c = ∑ j ∈ R, a j • j) →
          ell ≤ r) ∧
        ∃ L : Finset (Fin k → ZMod q),
          L ⊆ C ∧ L.card = ell ∧ c = ∑ i ∈ L, i

end Audit.A3836s39
