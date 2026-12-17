import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4197s11

noncomputable def genPoly3p (p : ℕ) (ω : ZMod p) (r₁ r₂ r₃ : ℕ) : Polynomial (ZMod p) :=
  (Polynomial.X - Polynomial.C 1) ^ r₁ *
  (Polynomial.X - Polynomial.C ω) ^ r₂ *
  (Polynomial.X - Polynomial.C (ω ^ 2)) ^ r₃

noncomputable def vecToPoly {n : ℕ} {p : ℕ} (c : Fin n → ZMod p) : Polynomial (ZMod p) :=
  ∑ i : Fin n, Polynomial.monomial i.val (c i)

def code3p (p : ℕ) (ω : ZMod p) (r₁ r₂ r₃ : ℕ) : Set (Fin (3 * p) → ZMod p) :=
  {c | ∃ q h : Polynomial (ZMod p),
    vecToPoly c = q * genPoly3p p ω r₁ r₂ r₃ + h * (Polynomial.X ^ (3 * p) - 1)}

def pairDist {n : ℕ} {p : ℕ} (hn : 0 < n) (x y : Fin n → ZMod p) : ℕ :=
  (Finset.univ.filter (fun i : Fin n =>
    x i ≠ y i ∨
    x ⟨(i.val + 1) % n, Nat.mod_lt _ hn⟩ ≠ y ⟨(i.val + 1) % n, Nat.mod_lt _ hn⟩)).card

def minPairDistIs {n : ℕ} {p : ℕ} (hn : 0 < n) (C : Set (Fin n → ZMod p)) (d : ℕ) : Prop :=
  IsLeast {w : ℕ | ∃ x ∈ C, ∃ y ∈ C, x ≠ y ∧ pairDist hn x y = w} d

def claim_1 : Prop :=
  ∀ (p : ℕ) (hp : p.Prime) (ω : ZMod p),
    Odd p →
    IsPrimitiveRoot ω 3 →
    ∀ (r₂ r₃ : ℕ),
      r₃ ≤ r₂ → r₂ ≤ 3 →
      3 ≤ r₂ + r₃ → r₂ + r₃ ≤ 6 →
      minPairDistIs (by have := hp.pos; omega) (code3p p ω 3 r₂ r₃) 8

end Audit.A4197s11
