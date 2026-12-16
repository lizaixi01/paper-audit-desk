import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2892s47

def pentNum (j : ℤ) : ℤ := j * (3 * j - 1) / 2

def etaCoeff (m N : ℕ) : ℚ :=
  (Finset.Icc (-(N : ℤ)) (N : ℤ)).sum (fun j =>
    if (m : ℤ) * pentNum j = (N : ℤ) then (-1 : ℚ) ^ j.natAbs else 0)

def convCoeff (a b : ℕ → ℚ) (n : ℕ) : ℚ :=
  (Finset.range (n + 1)).sum (fun i => a i * b (n - i))

def powCoeff (a : ℕ → ℚ) : ℕ → ℕ → ℚ
  | 0, n => if n = 0 then 1 else 0
  | k + 1, n => convCoeff (powCoeff a k) a n

def etaPowCoeff (m k : ℕ) : ℕ → ℚ := powCoeff (etaCoeff m) k

def invEtaAux (m : ℕ) : ℕ → ℕ → ℚ
  | 0, n => if n = 0 then 1 else 0
  | N + 1, n =>
      if n ≤ N then invEtaAux m N n
      else if n = N + 1 then
        - (Finset.range (N + 1)).sum (fun k =>
            etaCoeff m (k + 1) * invEtaAux m N (N - k))
      else 0

def invEtaCoeff (m n : ℕ) : ℚ := invEtaAux m n n

def shiftCoeff (a : ℕ → ℚ) (s n : ℕ) : ℚ :=
  if n < s then 0 else a (n - s)

def sigma1q (N : ℕ) : ℚ := (Nat.divisors N).sum (fun d => (d : ℚ))

def e2n23Coeff (N : ℕ) : ℚ :=
  if N = 0 then 1
  else (24 : ℚ) / 22 * (sigma1q N - (if 23 ∣ N then sigma1q (N / 23) else 0))

def prod4Coeff (a b c d : ℕ → ℚ) (n : ℕ) : ℚ :=
  convCoeff (convCoeff a b) (convCoeff c d) n

def f23ABCoeff (n : ℕ) : ℚ :=
  (23 / 12 : ℚ) * e2n23Coeff n
    - 69 * shiftCoeff (convCoeff (etaPowCoeff 1 2) (etaPowCoeff 23 2)) 2 n
    + 92 * shiftCoeff (convCoeff (etaPowCoeff 2 2) (etaPowCoeff 46 2)) 4 n
    + 92 * shiftCoeff (prod4Coeff (etaCoeff 1) (etaCoeff 2) (etaCoeff 23) (etaCoeff 46)) 3 n
    + 23 * shiftCoeff
        (convCoeff (convCoeff (etaPowCoeff 1 3) (etaPowCoeff 23 3))
          (convCoeff (invEtaCoeff 2) (invEtaCoeff 46))) 1 n

def claim_1 : Prop :=
  f23ABCoeff 0 = 23 / 12 ∧
  f23ABCoeff 1 = 0 ∧
  f23ABCoeff 2 = 0 ∧
  f23ABCoeff 3 = 23 ∧
  f23ABCoeff 4 = 23 ∧
  f23ABCoeff 5 = 0 ∧
  f23ABCoeff 6 = 23 ∧
  f23ABCoeff 7 = 0 ∧
  f23ABCoeff 8 = 46 ∧
  f23ABCoeff 9 = 23

end Audit.A2892s47
