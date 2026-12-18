import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3065s1

structure Framing (n r1 r2 r3 : ℕ) where
  B1 : Matrix (Fin n) (Fin n) ℂ
  B2 : Matrix (Fin n) (Fin n) ℂ
  B3 : Matrix (Fin n) (Fin n) ℂ
  I12 : Matrix (Fin n) (Fin r3) ℂ
  J12 : Matrix (Fin r3) (Fin n) ℂ
  I13 : Matrix (Fin n) (Fin r2) ℂ
  J13 : Matrix (Fin r2) (Fin n) ℂ
  I23 : Matrix (Fin n) (Fin r1) ℂ
  J23 : Matrix (Fin r1) (Fin n) ℂ

def commutator {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) :=
  A*B-B*A

def moment12 {n r1 r2 r3 : ℕ} (D : Framing n r1 r2 r3) :=
  commutator D.B1 D.B2 + D.I12 * D.J12

def moment13 {n r1 r2 r3 : ℕ} (D : Framing n r1 r2 r3) :=
  commutator D.B1 D.B3 + D.I13 * D.J13

def moment23 {n r1 r2 r3 : ℕ} (D : Framing n r1 r2 r3) :=
  commutator D.B2 D.B3 + D.I23 * D.J23

def potential {n r1 r2 r3 : ℕ} (D : Framing n r1 r2 r3) : ℂ :=
  Matrix.trace (D.B3 * moment12 D + D.B2 * moment13 D + D.B1 * moment23 D)

set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  ∀ (n r1 r2 r3 : ℕ) (D : Framing n r1 r2 r3),
    (∀ X, HasDerivAt (fun t : ℂ => potential {D with B1 := D.B1 + t • X})
      (Matrix.trace (moment23 D * X)) 0) ∧
    (∀ X, HasDerivAt (fun t : ℂ => potential {D with B2 := D.B2 + t • X})
      (Matrix.trace (moment13 D * X)) 0) ∧
    (∀ X, HasDerivAt (fun t : ℂ => potential {D with B3 := D.B3 + t • X})
      (Matrix.trace (moment12 D * X)) 0) ∧
    (∀ X, HasDerivAt (fun t : ℂ => potential {D with I12 := D.I12 + t • X})
      (Matrix.trace (D.J12 * D.B3 * X)) 0) ∧
    (∀ X, HasDerivAt (fun t : ℂ => potential {D with J12 := D.J12 + t • X})
      (Matrix.trace (D.B3 * D.I12 * X)) 0) ∧
    (∀ X, HasDerivAt (fun t : ℂ => potential {D with I13 := D.I13 + t • X})
      (Matrix.trace (D.J13 * D.B2 * X)) 0) ∧
    (∀ X, HasDerivAt (fun t : ℂ => potential {D with J13 := D.J13 + t • X})
      (Matrix.trace (D.B2 * D.I13 * X)) 0) ∧
    (∀ X, HasDerivAt (fun t : ℂ => potential {D with I23 := D.I23 + t • X})
      (Matrix.trace (D.J23 * D.B1 * X)) 0) ∧
    (∀ X, HasDerivAt (fun t : ℂ => potential {D with J23 := D.J23 + t • X})
      (Matrix.trace (D.B1 * D.I23 * X)) 0)

end Audit.A3065s1
