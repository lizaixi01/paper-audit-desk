import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3837s65

noncomputable def RatSeq := Nat → ℚ

noncomputable def tailZero (rho : RatSeq) (n : Nat) : Prop :=
  ∀ i, n ≤ i → rho i = 0

noncomputable def finiteSupport (rho : RatSeq) : Prop :=
  ∃ n, tailZero rho n

noncomputable def nonnegativeSeq (rho : RatSeq) : Prop :=
  ∀ i, 0 ≤ rho i

noncomputable def extendedDomain (rho : RatSeq) : Prop :=
  finiteSupport rho ∧ nonnegativeSeq rho

noncomputable def supportBound (rho : RatSeq) : Nat := by
  classical
  exact if h : ∃ n, tailZero rho n then Nat.find h else 0

noncomputable def noNonzero (rho : RatSeq) : Prop :=
  ∀ n, rho n = 0

noncomputable def smallestNonzero (rho : RatSeq) : Option Nat := by
  classical
  exact if h : ∃ n, rho n ≠ 0 then some (Nat.find h) else none

noncomputable def largestWitness (rho : RatSeq) (n : Nat) : Prop :=
  rho n ≠ 0 ∧ ∀ m, n < m → rho m = 0

noncomputable def largestNonzero (rho : RatSeq) : Option Nat := by
  classical
  exact if h : ∃ n, largestWitness rho n then some (Nat.find h) else none

noncomputable def unitSeq (i : Nat) : RatSeq :=
  fun j => if i = j then 1 else 0

noncomputable def subSeq (rho sigma : RatSeq) : RatSeq :=
  fun i => rho i - sigma i

noncomputable def scaleSeq (q : ℚ) (rho : RatSeq) : RatSeq :=
  fun i => q * rho i

noncomputable def P_K (a b : Nat) (lam : ℝ) : ℝ :=
  Real.rpow (1 + lam) (a : ℝ) +
    Real.rpow (1 + lam) (b : ℝ) - 1

noncomputable def P_Clique (k : Nat) (lam : ℝ) : ℝ :=
  (k : ℝ) * lam + 1

noncomputable def secondUpdate (rho : RatSeq) (d D : Nat) : RatSeq :=
  subSeq
    (subSeq rho (scaleSeq (rho d) (unitSeq d)))
    (scaleSeq ((d : ℚ) / (D : ℚ) * rho d) (unitSeq D))

noncomputable def thirdUpdate (rho : RatSeq) (d D : Nat) : RatSeq :=
  subSeq
    (subSeq rho (scaleSeq ((D : ℚ) / (d : ℚ) * rho D) (unitSeq d)))
    (scaleSeq (rho D) (unitSeq D))

structure FRecursion where
  f_min : RatSeq → ℝ → ℝ
  f_max : RatSeq → ℝ → ℝ
  f_min_eq : ∀ rho lam, extendedDomain rho → 0 < lam →
    f_min rho lam =
      ∏ i ∈ Finset.range (supportBound rho),
        Real.rpow (P_Clique (i + 1) lam)
          ((rho i / ((i + 1 : Nat) : ℚ) : ℝ))
  base : ∀ rho lam, extendedDomain rho → 0 < lam →
    noNonzero rho →
    f_max rho lam = Real.rpow 2 (rho 0)
  second : ∀ rho lam d D, extendedDomain rho → 0 < lam →
    smallestNonzero rho = some d →
    largestNonzero rho = some D →
    (d : ℚ) * rho d ≤ (D : ℚ) * rho D →
    f_max rho lam =
      Real.rpow (P_K d D lam) ((rho d / (D : ℚ) : ℝ)) *
        f_max (secondUpdate rho d D) lam
  third : ∀ rho lam d D, extendedDomain rho → 0 < lam →
    smallestNonzero rho = some d →
    largestNonzero rho = some D →
    (D : ℚ) * rho D ≤ (d : ℚ) * rho d →
    f_max rho lam =
      Real.rpow (P_K d D lam) ((rho D / (d : ℚ) : ℝ)) *
        f_max (thirdUpdate rho d D) lam

def claim_1 : Prop := Nonempty FRecursion

end Audit.A3837s65
