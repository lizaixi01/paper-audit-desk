import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3351s16

noncomputable def qroot (q : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / q)

noncomputable def aperiodicCorrelation {q L : ℕ} (a b : Fin L → ZMod q) (τ : ℤ) : ℂ :=
  if h : 0 ≤ τ ∧ τ < (L : ℤ) then
    ∑ i : Fin (L - τ.toNat),
      qroot q ^ (a ⟨i.val, by have h1 := i.isLt; have h2 := h.1; have h3 := h.2; omega⟩ -
        b ⟨i.val + τ.toNat, by have h1 := i.isLt; have h2 := h.1; have h3 := h.2; omega⟩).val
  else if h : 1 - (L : ℤ) ≤ τ ∧ τ ≤ -1 then
    ∑ i : Fin (L - (-τ).toNat),
      qroot q ^ (a ⟨i.val + (-τ).toNat, by have h1 := i.isLt; have h2 := h.1; have h3 := h.2; omega⟩ -
        b ⟨i.val, by have h1 := i.isLt; have h2 := h.1; have h3 := h.2; omega⟩).val
  else 0

noncomputable def setCorrelation {q N L : ℕ} (A B : Fin N → Fin L → ZMod q) (τ : ℤ) : ℂ :=
  ∑ n : Fin N, aperiodicCorrelation (A n) (B n) τ

def IsMOCSS {q M N L : ℕ} (C : Fin M → Fin N → Fin L → ZMod q) : Prop :=
  (∀ m : Fin M, setCorrelation (C m) (C m) 0 = (N * L : ℂ)) ∧
  (∀ m : Fin M, ∀ τ : ℤ, τ ≠ 0 → |τ| ≤ (L : ℤ) - 1 → setCorrelation (C m) (C m) τ = 0) ∧
  (∀ m₁ m₂ : Fin M, m₁ ≠ m₂ → ∀ τ : ℤ, |τ| ≤ (L : ℤ) - 1 →
    setCorrelation (C m₁) (C m₂) τ = 0)

def IsCCC {q M L : ℕ} (A : Fin M → Fin M → Fin L → ZMod q) : Prop :=
  IsMOCSS A

def concatMatrix {q M L₁ L₂ : ℕ}
    (A : Fin M → Fin M → Fin L₁ → ZMod q)
    (B : Fin M → Fin M → Fin L₂ → ZMod q)
    (m : Fin M) : Fin (2 * M) → Fin (L₁ + L₂) → ZMod q :=
  fun r i =>
    if hi : i.val < L₁ then
      if hr : r.val < M then
        A m ⟨r.val, hr⟩ ⟨i.val, hi⟩
      else
        A m ⟨r.val - M, by have := r.isLt; omega⟩ ⟨i.val, hi⟩
    else
      if hr : r.val < M then
        B m ⟨r.val, hr⟩ ⟨i.val - L₁, by have := i.isLt; omega⟩
      else
        -(B m ⟨r.val - M, by have := r.isLt; omega⟩ ⟨i.val - L₁, by have := i.isLt; omega⟩)

def claim_1 : Prop :=
  ∀ (q M L₁ L₂ : ℕ), 2 ≤ q →
    ∀ (A : Fin M → Fin M → Fin L₁ → ZMod q)
      (B : Fin M → Fin M → Fin L₂ → ZMod q),
      IsCCC A → IsCCC B →
      IsMOCSS (concatMatrix A B)

end Audit.A3351s16
