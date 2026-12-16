import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2600s1

def cyclicNext (n : ℕ) (i : Fin n) : Fin n :=
  if h : i.val + 1 < n then ⟨i.val + 1, h⟩
  else ⟨0, by have := i.isLt; omega⟩

noncomputable def symbolPairDist (p n : ℕ) (x y : Fin n → ZMod p) : ℕ :=
  {i : Fin n | (x i, x (cyclicNext n i)) ≠ (y i, y (cyclicNext n i))}.ncard

noncomputable def minSymbolPairDist (p n : ℕ) (C : Set (Fin n → ZMod p)) : ℕ :=
  sInf {d : ℕ | ∃ x ∈ C, ∃ y ∈ C, x ≠ y ∧ d = symbolPairDist p n x y}

noncomputable def genPoly421 (p : ℕ) (ω : ZMod p) : Polynomial (ZMod p) :=
  (Polynomial.X - 1) ^ 4 * (Polynomial.X - Polynomial.C ω) ^ 2 *
    (Polynomial.X - Polynomial.C (ω ^ 2))

noncomputable def code421 (p : ℕ) (ω : ZMod p) : Set (Fin (3 * p) → ZMod p) :=
  {c | ∃ f : Polynomial (ZMod p), f.natDegree < 3 * p - 7 ∧
    ∀ i : Fin (3 * p), c i = (genPoly421 p ω * f).coeff i.val}

def claim_1 : Prop :=
  ∀ (p : ℕ), Nat.Prime p → Odd p → ∀ (ω : ZMod p), IsPrimitiveRoot ω 3 →
    minSymbolPairDist p (3 * p) (code421 p ω) = 9 ∧
    (code421 p ω).ncard = p ^ (3 * p - 9 + 2)

end Audit.A2600s1
