import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3111s5

def columnMinor {R : Type*} {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) R)
    (S : {S : Finset (Fin n) // S.card = m}) :
    Matrix (Fin m) (Fin m) R :=
  A.submatrix id (S.1.orderEmbOfFin S.2)

def claim_1 : Prop :=
  ∀ {R : Type*} [CommRing R] {m n : ℕ}, m ≤ n →
    ∀ A B : Matrix (Fin m) (Fin n) R,
      Matrix.det (A * Matrix.transpose B) =
        ∑ S : {S : Finset (Fin n) // S.card = m},
          Matrix.det (columnMinor A S) *
          Matrix.det (columnMinor B S)

end Audit.A3111s5
