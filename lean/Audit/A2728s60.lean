import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2728s60

noncomputable def bigP (a : ℕ) : ℕ := a.primeFactors.sup id

def Lset (a : ℕ) : Set ℕ :=
  {n | a ∣ n ∧ ∀ p ∈ (n / a).primeFactors, bigP a ≤ p}

def IsLPrimitive (A : Set ℕ) : Prop :=
  (∀ a ∈ A, 1 < a) ∧ ∀ a ∈ A, ∀ a' ∈ A, a ≠ a' → a' ∉ Lset a

noncomputable def fVal (a : ℕ) : ℝ := 1 / ((a : ℝ) * Real.log (a : ℝ))

noncomputable def fSet (A : Set ℕ) : ℝ := ∑' a : A, fVal (a : ℕ)

noncomputable def natDensity (S : Set ℕ) : ℝ :=
  Filter.limsup (fun x : ℕ => ((S ∩ Set.Icc 1 x).ncard : ℝ) / (x : ℝ)) Filter.atTop

def claim_1 : Prop :=
  ∀ A : Set ℕ, IsLPrimitive A → ∀ q : ℕ, q.Prime →
    fSet (A ∩ Lset q) <
      max (fVal q) (Real.exp Real.eulerMascheroniConstant * natDensity (Lset q))

end Audit.A2728s60
