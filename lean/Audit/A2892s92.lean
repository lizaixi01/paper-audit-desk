import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2892s92

open scoped BigOperators
open Filter

structure IntegralMatrix where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ

def detOne (M : IntegralMatrix) : Prop := M.a*M.d - M.b*M.c = 1

def subgroup (M : IntegralMatrix) : Prop :=
  (detOne M ∧ 24 ∣ M.c) ∧ 12 ∣ M.b

def overgroup (M : IntegralMatrix) : Prop :=
  (detOne M ∧ 2 ∣ M.c) ∧ 12 ∣ M.a*(M.c/2) - M.b*M.d

def product (A B : IntegralMatrix) : IntegralMatrix :=
  ⟨A.a*B.a+A.b*B.c, A.a*B.b+A.b*B.d, A.c*B.a+A.d*B.c, A.c*B.b+A.d*B.d⟩

def leftCoset (M : IntegralMatrix) : Set IntegralMatrix :=
  {P | ∃ A, subgroup A ∧ product A M = P}

def allCosets : Set (Set IntegralMatrix) :=
  {S | ∃ M, overgroup M ∧ leftCoset M = S}

noncomputable def exponential (u : ℝ) : ℂ :=
  Complex.exp (u * (2 * Real.pi * Complex.I))

noncomputable def sawtooth (a : ℤ) (b : ℕ) : ℝ :=
  if a % b = 0 then 0 else (↑(a % b) : ℝ) / b - 1/2

noncomputable def dedekindMultiplier (d : ℤ) (c : ℕ) : ℂ :=
  Complex.exp ((Real.pi * Complex.I) *
    (↑(∑ j ∈ Finset.range c, sawtooth (d*(j+1)) c * sawtooth (j+1) c) : ℂ))

noncomputable def kloosterman (k : ℤ) (n h c : ℕ) : ℂ :=
  ∑ j ∈ Finset.range (n*c), if Nat.Coprime (j+1) (n*c) then
    dedekindMultiplier (j+1) (n*c)^(-3 : ℤ) *
      exponential (-(c:ℝ)*(j+1)/h) * exponential ((k:ℝ)*(j+1)/(n*c))
  else 0

noncomputable def zetaTerm (k : ℤ) (n h c : ℕ) : ℂ :=
  kloosterman k n h c * (↑(((n:ℝ)*c)^(-3/2 : ℝ)) : ℂ)

def zetaLimit (k : ℕ) (z : ℂ) : Prop :=
  Tendsto (fun N : ℕ => ∑ c ∈ Finset.Icc 1 N, zetaTerm k 12 12 c) atTop (nhds z)

noncomputable def primeProduct (m : ℕ) : ℝ :=
  ∏ p ∈ m.primeFactors, ((p:ℝ)+1)/p

noncomputable def t3Factor (D n h : ℝ) : ℝ :=
  (6.124*n^(35/6:ℝ)*h^(47/6:ℝ) - 3.09*n^(23/4:ℝ)*h^(31/4:ℝ) +
   64.32*n^(29/6:ℝ)*h^7 - 23*n^(19/4:ℝ)*h^7) * |D| +
  (0.146*n^(47/6:ℝ)*h^(65/6:ℝ) - 0.114*n^(31/4:ℝ)*h^(43/4:ℝ) +
   2.51*n^(35/6:ℝ)*h^10 - 0.74*n^(23/4:ℝ)*h^10) * |D|^(3/2:ℝ)

set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  Nonempty (↥allCosets ≃ Fin 12) ∧
    ∀ k : ℕ, 100 < k → ∃ z, zetaLimit k z ∧
      ‖z‖ ≤ primeProduct (24*12) * t3Factor (1-8*(k:ℝ)) 24 12 *
        (1+2.13*|1-8*(k:ℝ)|^(1/8:ℝ)*Real.log |1-8*(k:ℝ)|)/12

end Audit.A2892s92
