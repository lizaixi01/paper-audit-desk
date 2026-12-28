import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3636s43

open scoped BigOperators

def signedDegree {n m : ℕ} (end1 end2 : Fin m → Fin n) (v : Fin n) : ℤ :=
  ∑ e : Fin m, if end1 e = v ∨ end2 e = v then (1 : ℤ) else 0

def signedAdjacency {n m : ℕ} (end1 end2 : Fin m → Fin n)
    (sigma : Fin m → ℤ) : Matrix (Fin n) (Fin n) ℤ :=
  fun u v =>
    ∑ e : Fin m,
      if (end1 e = u ∧ end2 e = v) ∨
          (end1 e = v ∧ end2 e = u) then
        sigma e
      else 0

def signedDegreeMatrix {n m : ℕ} (end1 end2 : Fin m → Fin n) :
    Matrix (Fin n) (Fin n) ℤ :=
  fun u v => if u = v then signedDegree end1 end2 u else 0

def signedLaplacian {n m : ℕ} (end1 end2 : Fin m → Fin n)
    (sigma : Fin m → ℤ) : Matrix (Fin n) (Fin n) ℤ :=
  fun u v =>
    signedDegreeMatrix end1 end2 u v -
      signedAdjacency end1 end2 sigma u v

def IsIncidence {n m : ℕ} (end1 end2 : Fin m → Fin n)
    (sigma : Fin m → ℤ) (H : Matrix (Fin n) (Fin m) ℤ) : Prop :=
  (∀ (v : Fin n) (e : Fin m),
    ((v ≠ end1 e ∧ v ≠ end2 e) → H v e = 0) ∧
    ((v = end1 e ∨ v = end2 e) → H v e = 1 ∨ H v e = -1)) ∧
  (∀ e : Fin m,
    H (end1 e) e * H (end2 e) e = -sigma e)

def claim_1 : Prop :=
  ∀ (n m : ℕ) (end1 end2 : Fin m → Fin n) (sigma : Fin m → ℤ)
    (H : Matrix (Fin n) (Fin m) ℤ),
    (∀ e : Fin m, end1 e ≠ end2 e) →
    (∀ e f : Fin m,
      ((end1 e = end1 f ∧ end2 e = end2 f) ∨
        (end1 e = end2 f ∧ end2 e = end1 f)) → e = f) →
    (∀ e : Fin m, sigma e = 1 ∨ sigma e = -1) →
    IsIncidence end1 end2 sigma H →
    H * Matrix.transpose H = signedLaplacian end1 end2 sigma

end Audit.A3636s43
