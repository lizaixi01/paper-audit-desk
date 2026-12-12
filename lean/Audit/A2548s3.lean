import Mathlib

set_option autoImplicit false

namespace Audit.A2548s3

noncomputable def phi3Poly (p : ℕ) : Polynomial (ZMod 2) :=
  ∑ t ∈ Finset.range p, Polynomial.X ^ (t * p)

noncomputable def genPoly (p : ℕ) (s : ℕ → ZMod 2) : Polynomial (ZMod 2) :=
  ∑ n ∈ Finset.range (2 * p ^ 2), Polynomial.C (s n) * Polynomial.X ^ n

def wtU (p : ℕ) (s : ℕ → ZMod 2) (i : ℕ) : ℕ :=
  (Finset.filter (fun t => s (i + 2 * t * p) ≠ 0) (Finset.range p)).card

def claim_1 : Prop :=
  ∀ (p : ℕ), Nat.Prime p → 3 < p → ∀ (s : ℕ → ZMod 2),
    (phi3Poly p) ^ 2 ∣ genPoly p s ↔
      ∀ (i : ℕ), 0 ≤ i ∧ i < 2 * p → wtU p s i ∈ ({0, p} : Set ℕ)

end Audit.A2548s3
