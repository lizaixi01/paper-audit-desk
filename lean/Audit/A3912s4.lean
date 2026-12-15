import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3912s4

def claim_1 : Prop :=
  ∀ (R : Type) [CommRing R] (n : ℕ) (c : Fin n → R) (X Y : Fin n → R),
    0 < n →
    Matrix.det
      (Matrix.of fun i j =>
        Polynomial.eval (X i * Y j)
          (∑ k : Fin n, Polynomial.C (c k) * Polynomial.X ^ k.val)) =
      (∏ i : Fin n, c i) *
        ∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j : Fin n => i < j),
          (X j - X i) * (Y j - Y i)

end Audit.A3912s4
