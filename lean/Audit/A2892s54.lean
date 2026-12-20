import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2892s54

open Finset

-- Write t for q^(1/2). The two theta constants are 1 + 2 sum_{j>0} (±1)^j t^(j²).
def theta (sign : ℤ) (n : ℕ) : ℤ :=
  (if n = 0 then 1 else 0) + 2 * ∑ j ∈ Icc 1 n, if j*j = n then sign^j else 0

def conv (a b : ℕ → ℤ) (n : ℕ) : ℤ := ∑ i ∈ range (n+1), a i * b (n-i)

def thetaFourth (sign : ℤ) : ℕ → ℤ := conv (conv (theta sign) (theta sign)) (conv (theta sign) (theta sign))

def thetaPair : ℕ → ℤ := conv (theta 1) (theta (-1))

def thetaSum (n : ℕ) : ℤ := thetaFourth 1 n + thetaFourth (-1) n

-- The three printed power series assertions, including the congruence of the constant term.
def claim_1 : Prop :=
  (∀ n, if n = 0 then thetaPair n = 1 else if n % 2 = 0 then (4:ℤ) ∣ thetaPair n else thetaPair n = 0) ∧
  (∀ n, if n = 0 then thetaSum n = 2 else if n % 2 = 0 then (12:ℤ) ∣ thetaSum n else thetaSum n = 0) ∧
  (∀ n, Int.ModEq 3 (thetaSum n) (if n = 0 then 1 else 0))

end Audit.A2892s54
