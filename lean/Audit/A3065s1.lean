import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3065s1

def rankOf (r1 r2 r3 : Nat) (c : Fin 3) : Nat :=
  match c with
  | 0 => r1
  | 1 => r2
  | 2 => r3

def cOf (a b : Fin 3) : Fin 3 :=
  match a, b with
  | 0, 1 => 2
  | 0, 2 => 1
  | 1, 0 => 2
  | 1, 2 => 0
  | 2, 0 => 1
  | 2, 1 => 0
  | _, _ => 0

structure FramingData (r1 r2 r3 n : Nat) where
  B : Fin 3 → Matrix (Fin n) (Fin n) ℂ
  I : ∀ (a b : Fin 3), Matrix (Fin n) (Fin (rankOf r1 r2 r3 (cOf a b))) ℂ
  J : ∀ (a b : Fin 3), Matrix (Fin (rankOf r1 r2 r3 (cOf a b))) (Fin n) ℂ

def momentMap {r1 r2 r3 n : Nat} (d : FramingData r1 r2 r3 n)
    (p q : Fin 3) : Matrix (Fin n) (Fin n) ℂ :=
  if p.val < q.val then
    d.B p * d.B q - d.B q * d.B p + d.I p q * d.J p q
  else if q.val < p.val then
    d.B q * d.B p - d.B p * d.B q + d.I q p * d.J q p
  else
    0

def framingPotential {r1 r2 r3 n : Nat} (d : FramingData r1 r2 r3 n) :
    Matrix (Fin n) (Fin n) ℂ :=
  d.B 2 * momentMap d 0 1 +
    d.B 1 * momentMap d 0 2 +
    d.B 0 * momentMap d 1 2

def framingDerivativeB {r1 r2 r3 n : Nat} (d : FramingData r1 r2 r3 n)
    (a : Fin 3) : Matrix (Fin n) (Fin n) ℂ :=
  match a with
  | 0 => momentMap d 1 2
  | 1 => momentMap d 0 2
  | 2 => momentMap d 0 1

def framingDerivativeI {r1 r2 r3 n : Nat} (d : FramingData r1 r2 r3 n)
    (a b : Fin 3) : Matrix (Fin (rankOf r1 r2 r3 (cOf a b))) (Fin n) ℂ :=
  d.J a b * d.B (cOf a b)

def framingDerivativeJ {r1 r2 r3 n : Nat} (d : FramingData r1 r2 r3 n)
    (a b : Fin 3) : Matrix (Fin n) (Fin (rankOf r1 r2 r3 (cOf a b))) ℂ :=
  d.B (cOf a b) * d.I a b

def claim_1 : Prop :=
  ∀ (r1 r2 r3 n : Nat) (d : FramingData r1 r2 r3 n)
    (a b c : Fin 3),
    a ≠ b → b ≠ c → c ≠ a →
      framingDerivativeB d a = momentMap d b c ∧
      framingDerivativeI d a b = d.J a b * d.B c ∧
      framingDerivativeJ d a b = d.B c * d.I a b

end Audit.A3065s1
