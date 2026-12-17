import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4197s7

noncomputable def genPoly3p (p : ℕ) (ω : ZMod p) (r₁ r₂ r₃ : ℕ) : Polynomial (ZMod p) :=
  (Polynomial.X - Polynomial.C 1) ^ r₁ *
  (Polynomial.X - Polynomial.C ω) ^ r₂ *
  (Polynomial.X - Polynomial.C (ω ^ 2)) ^ r₃

noncomputable def vecToPoly {n : ℕ} {p : ℕ} (c : Fin n → ZMod p) : Polynomial (ZMod p) :=
  ∑ i : Fin n, Polynomial.monomial i.val (c i)

def code3p (p : ℕ) (ω : ZMod p) (r₁ r₂ r₃ : ℕ) : Set (Fin (3 * p) → ZMod p) :=
  {c | ∃ q h : Polynomial (ZMod p),
    vecToPoly c = q * genPoly3p p ω r₁ r₂ r₃ + h * (Polynomial.X ^ (3 * p) - 1)}

def pairWeight {n : ℕ} {p : ℕ} (hn : 0 < n) (c : Fin n → ZMod p) : ℕ :=
  (Finset.univ.filter (fun i : Fin n =>
    c i ≠ 0 ∨ c ⟨(i.val + 1) % n, Nat.mod_lt _ hn⟩ ≠ 0)).card

def symPairCodeEquiv {n : ℕ} {p : ℕ} (hn : 0 < n) (C₁ C₂ : Set (Fin n → ZMod p)) : Prop :=
  ∃ (π : Equiv.Perm (Fin n)) (a : Fin n → (ZMod p)ˣ),
    let φ : (Fin n → ZMod p) → (Fin n → ZMod p) := fun c i => (a i : ZMod p) * c (π i)
    (∀ c, c ∈ C₁ ↔ φ c ∈ C₂) ∧
    (∀ c, pairWeight hn (φ c) = pairWeight hn c)

def claim_1 : Prop :=
  ∀ (p : ℕ) (hp : p.Prime) (ω : ZMod p),
    Odd p →
    IsPrimitiveRoot ω 3 →
    ∀ (r : Fin 3 → ℕ),
      (∀ i : Fin 3, r i ≤ p - 1) →
      ∀ (σ : Equiv.Perm (Fin 3)),
        symPairCodeEquiv (by have := hp.pos; omega)
          (code3p p ω (r 0) (r 1) (r 2))
          (code3p p ω (r (σ 0)) (r (σ 1)) (r (σ 2)))

end Audit.A4197s7
