import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A7905

/-- The Jordan property with a prescribed bound. -/
def IsJordanGroupWith (G : Type) [Group G] (J : ℕ) : Prop :=
  0 < J ∧ ∀ K : Subgroup G, Finite K →
    ∃ A : Subgroup G, A ≤ K ∧ (A.subgroupOf K).Normal ∧
      (∀ a b : A, a * b = b * a) ∧ A.relIndex K ≤ J

/-- A group is Jordan if some positive bound witnesses the property above. -/
def IsJordanGroup (G : Type) [Group G] : Prop :=
  ∃ J : ℕ, IsJordanGroupWith G J

/-- A subgroup of GL_n(k) is Zariski closed when it is the common zero set of a
family of polynomials in the matrix coefficients. Over an algebraically closed
field these are exactly the linear algebraic groups inside GL_n(k). -/
def IsZariskiClosedSubgroup {n : ℕ} {k : Type} [Field k]
    (G : Subgroup (Matrix.GeneralLinearGroup (Fin n) k)) : Prop :=
  ∃ S : Set (MvPolynomial (Fin n × Fin n) k),
    ∀ g : Matrix.GeneralLinearGroup (Fin n) k,
      g ∈ G ↔ ∀ p ∈ S, MvPolynomial.eval (fun ij => g ij.1 ij.2) p = 0

/-- Theorem 2.5: every linear algebraic group is Jordan, encoded as: every
Zariski-closed subgroup of GL_n(k) is a Jordan group. -/
def claim_2 : Prop :=
  ∀ (n : ℕ) (k : Type) [Field k] [IsAlgClosed k] [CharZero k]
    (G : Subgroup (Matrix.GeneralLinearGroup (Fin n) k)),
    IsZariskiClosedSubgroup G → IsJordanGroup G

end Audit.A7905
