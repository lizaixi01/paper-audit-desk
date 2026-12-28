import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3636s42

structure SignedGraph (V E : Type) where
  left : E → V
  right : E → V
  left_ne_right : ∀ e : E, left e ≠ right e
  simple : ∀ e f : E,
    ((left e = left f ∧ right e = right f) ∨
      (left e = right f ∧ right e = left f)) → e = f
  sign : E → ℤ
  sign_mem : ∀ e : E, sign e = 1 ∨ sign e = -1

def IsIncidenceMatrix {n m : ℕ} (S : SignedGraph (Fin n) (Fin m))
    (H : Matrix (Fin n) (Fin m) ℤ) : Prop :=
  (∀ (i : Fin n) (e : Fin m),
    H i e ≠ 0 ↔ i = S.left e ∨ i = S.right e) ∧
  (∀ (i : Fin n) (e : Fin m),
    (i = S.left e ∨ i = S.right e) →
      H i e = 1 ∨ H i e = -1) ∧
  (∀ e : Fin m,
    H (S.left e) e * H (S.right e) e = -(S.sign e))

def claim_1 : Prop :=
  ∀ (n m : ℕ) (S : SignedGraph (Fin n) (Fin m))
    (H K : Matrix (Fin n) (Fin m) ℤ),
    IsIncidenceMatrix S H → IsIncidenceMatrix S K →
      ∃ s : Fin m → ℤ,
        (∀ e : Fin m, s e = 1 ∨ s e = -1) ∧
          ∀ (i : Fin n) (e : Fin m), K i e = s e * H i e

end Audit.A3636s42
