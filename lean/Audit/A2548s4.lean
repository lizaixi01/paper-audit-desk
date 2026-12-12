import Mathlib

set_option autoImplicit false

namespace Audit.A2548s4

noncomputable def Phi3 (p : ℕ) : Polynomial (ZMod 2) :=
  ∑ l ∈ Finset.range p, Polynomial.X ^ (l * p)

noncomputable def genPoly (p : ℕ) (s : ℕ → ZMod 2) : Polynomial (ZMod 2) :=
  ∑ i ∈ Finset.range (2 * p ^ 2), Polynomial.C (s i) * Polynomial.X ^ i

def wtV (p : ℕ) (s : ℕ → ZMod 2) (j : ℕ) : ℕ :=
  Finset.card (Finset.filter (fun l => s (j + l * p) + s (j + p ^ 2 + l * p) ≠ 0) (Finset.range p))

def claim_1 : Prop :=
  ∀ (p : ℕ), Nat.Prime p → Odd p → ∀ (s : ℕ → ZMod 2),
    (Phi3 p ∣ genPoly p s ↔ ∀ j : ℕ, j < p → wtV p s j = 0 ∨ wtV p s j = p)

end Audit.A2548s4
