import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3345s10

def psOne : ℕ → ℤ :=
  fun n => if n = 0 then 1 else 0

def psMul (a b : ℕ → ℤ) : ℕ → ℤ :=
  fun n => Finset.sum (Finset.range (n + 1)) (fun k => a k * b (n - k))

def psFactor (j : ℕ) : ℕ → ℤ :=
  fun m => if m = 0 then 1 else if j ∣ m then 2 else 0

def psFactorInv (j : ℕ) : ℕ → ℤ :=
  fun m => if m = 0 then 1
    else if j ∣ m then 2 * (-1 : ℤ) ^ (m / j) else 0

def HSeries (n : ℕ) : ℕ → ℤ :=
  Nat.rec psOne (fun j prev => psMul prev (psFactor (j + 1))) n

def HInfinity : ℕ → ℤ :=
  fun n => HSeries n n

def HInvSeries (n : ℕ) : ℕ → ℤ :=
  Nat.rec psOne (fun j prev => psMul prev (psFactorInv (j + 1))) n

def HInfinityInv : ℕ → ℤ :=
  fun n => HInvSeries n n

def JacobiSumSeries : ℕ → ℤ :=
  fun n => Finset.sum (Finset.Icc (-(n : ℤ)) (n : ℤ))
    (fun k => if k * k = (n : ℤ) then (-1 : ℤ) ^ n else 0)

def claim_1 : Prop :=
  ∀ n : ℕ, JacobiSumSeries n = HInfinityInv n

end Audit.A3345s10
