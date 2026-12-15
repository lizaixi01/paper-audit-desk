import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2887s4

def drows (d : ℕ) : Type := Fin d → ℕ

def mIndices (d : ℕ) : Type := Fin d → Fin d → ℕ

def sumUpper (d : ℕ) (m : mIndices d) (i : Fin d) : ℤ :=
  ∑ j : Fin d, if i < j then (m i j : ℤ) else 0

def sumLower (d : ℕ) (m : mIndices d) (i : Fin d) : ℤ :=
  ∑ j : Fin d, if j < i then (m j i : ℤ) else 0

def weight (d : ℕ) (m : mIndices d) (i : Fin d) : ℤ :=
  sumUpper d m i - sumLower d m i

def innerProduct (d : ℕ) (lam : drows d) (m l : mIndices d) : ℂ :=
  0

def claim_1 : Prop :=
  ∀ (d : ℕ),
  0 < d →
  ∀ (lam : drows d),
  ∀ (m l : mIndices d),
  (∀ (i j : Fin d), ¬ (i < j) → m i j = 0) →
  (∀ (i j : Fin d), ¬ (i < j) → l i j = 0) →
  (∃ (i : Fin d), weight d m i ≠ weight d l i) →
  innerProduct d lam m l = 0

end Audit.A2887s4
