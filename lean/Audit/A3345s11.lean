import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3345s11

def thetaCoeff (n : ℕ) : ℤ :=
  Finset.sum (Finset.Icc (-(n : ℤ)) (n : ℤ))
    (fun k : ℤ => if k ^ 2 = (n : ℤ) then (1 : ℤ) else 0)

def leftCoeff (n : ℕ) : ℤ :=
  Finset.sum (Finset.Icc (-(n : ℤ)) (n : ℤ)) (fun a : ℤ =>
    Finset.sum (Finset.Icc (-(n : ℤ)) (n : ℤ)) (fun b : ℤ =>
      Finset.sum (Finset.Icc (-(n : ℤ)) (n : ℤ)) (fun c : ℤ =>
        Finset.sum (Finset.Icc (-(n : ℤ)) (n : ℤ)) (fun d : ℤ =>
          if a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = (n : ℤ)
          then (1 : ℤ) else 0))))

def rightTermCoeff (k n : ℕ) : ℤ :=
  if k ∣ n then
    (-1 : ℤ) ^ ((k + 1) * (n / k + 1)) * ((n / k : ℕ) : ℤ)
  else
    0

def rightCoeff (n : ℕ) : ℤ :=
  (if n = 0 then (1 : ℤ) else 0) +
    8 * Finset.sum (Finset.Icc 1 n)
      (fun k : ℕ => rightTermCoeff k n)

def claim_1 : Prop :=
  ∀ n : ℕ, leftCoeff n = rightCoeff n

end Audit.A3345s11
