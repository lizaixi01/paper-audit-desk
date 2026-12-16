import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3775s6

noncomputable def ξ (q : ℕ) : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (q : ℂ))

noncomputable def seqC (q : ℕ) (L : ℕ) (a : Fin L → ZMod q) : Fin L → ℂ :=
  fun i => (ξ q) ^ (a i).val

noncomputable def arrC (q : ℕ) (L₁ L₂ : ℕ) (c : Fin L₁ → Fin L₂ → ZMod q) :
    Fin L₁ → Fin L₂ → ℂ :=
  fun i g => (ξ q) ^ (c i g).val

noncomputable def ACCF1 (L : ℕ) (A B : Fin L → ℂ) (u : ℤ) : ℂ :=
  if h : 0 ≤ u ∧ u < (L : ℤ) then
    ∑ i : Fin (L - u.toNat),
      A ⟨i.val + u.toNat, by have := i.isLt; have := h.1; have := h.2; omega⟩ *
        (starRingEnd ℂ) (B ⟨i.val, by have := i.isLt; have := h.1; have := h.2; omega⟩)
  else if h : -(L : ℤ) < u ∧ u < 0 then
    ∑ i : Fin (L - (-u).toNat),
      A ⟨i.val, by have := i.isLt; have := h.1; have := h.2; omega⟩ *
        (starRingEnd ℂ)
          (B ⟨i.val + (-u).toNat, by have := i.isLt; have := h.1; have := h.2; omega⟩)
  else 0

noncomputable def AACF1 (L : ℕ) (A : Fin L → ℂ) (u : ℤ) : ℂ := ACCF1 L A A u

def IsZCP (q L Z : ℕ) (a b : Fin L → ZMod q) : Prop :=
  Z ≤ L ∧
  AACF1 L (seqC q L a) 0 + AACF1 L (seqC q L b) 0 = 2 * (L : ℂ) ∧
  ∀ u : ℤ, -(Z : ℤ) < u → u < (Z : ℤ) → u ≠ 0 →
    AACF1 L (seqC q L a) u + AACF1 L (seqC q L b) u = 0

noncomputable def ACCF2 (L₁ L₂ : ℕ) (C D : Fin L₁ → Fin L₂ → ℂ) (u₁ u₂ : ℤ) : ℂ :=
  if h₁ : 0 ≤ u₁ ∧ u₁ < (L₁ : ℤ) then
    if h₂ : 0 ≤ u₂ ∧ u₂ < (L₂ : ℤ) then
      ∑ i : Fin (L₁ - u₁.toNat), ∑ g : Fin (L₂ - u₂.toNat),
        D ⟨i.val + u₁.toNat, by have := i.isLt; have := h₁.1; have := h₁.2; omega⟩
          ⟨g.val + u₂.toNat, by have := g.isLt; have := h₂.1; have := h₂.2; omega⟩ *
          (starRingEnd ℂ)
            (D ⟨i.val, by have := i.isLt; have := h₁.1; have := h₁.2; omega⟩
              ⟨g.val, by have := g.isLt; have := h₂.1; have := h₂.2; omega⟩)
    else if h₂ : -(L₂ : ℤ) < u₂ ∧ u₂ < 0 then
      ∑ i : Fin (L₁ - u₁.toNat), ∑ g : Fin (L₂ - (-u₂).toNat),
        D ⟨i.val + u₁.toNat, by have := i.isLt; have := h₁.1; have := h₁.2; omega⟩
          ⟨g.val, by have := g.isLt; have := h₂.1; have := h₂.2; omega⟩ *
          (starRingEnd ℂ)
            (D ⟨i.val, by have := i.isLt; have := h₁.1; have := h₁.2; omega⟩
              ⟨g.val + (-u₂).toNat, by have := g.isLt; have := h₂.1; have := h₂.2; omega⟩)
    else 0
  else if h₁ : -(L₁ : ℤ) < u₁ ∧ u₁ < 0 then
    if h₂ : 0 ≤ u₂ ∧ u₂ < (L₂ : ℤ) then
      ∑ i : Fin (L₁ - (-u₁).toNat), ∑ g : Fin (L₂ - u₂.toNat),
        D ⟨i.val, by have := i.isLt; have := h₁.1; have := h₁.2; omega⟩
          ⟨g.val + u₂.toNat, by have := g.isLt; have := h₂.1; have := h₂.2; omega⟩ *
          (starRingEnd ℂ)
            (D ⟨i.val + (-u₁).toNat, by have := i.isLt; have := h₁.1; have := h₁.2; omega⟩
              ⟨g.val, by have := g.isLt; have := h₂.1; have := h₂.2; omega⟩)
    else if h₂ : -(L₂ : ℤ) < u₂ ∧ u₂ < 0 then
      ∑ i : Fin (L₁ - (-u₁).toNat), ∑ g : Fin (L₂ - (-u₂).toNat),
        D ⟨i.val, by have := i.isLt; have := h₁.1; have := h₁.2; omega⟩
          ⟨g.val, by have := g.isLt; have := h₂.1; have := h₂.2; omega⟩ *
          (starRingEnd ℂ)
            (D ⟨i.val + (-u₁).toNat, by have := i.isLt; have := h₁.1; have := h₁.2; omega⟩
              ⟨g.val + (-u₂).toNat, by have := g.isLt; have := h₂.1; have := h₂.2; omega⟩)
    else 0
  else 0

noncomputable def AACF2 (L₁ L₂ : ℕ) (C : Fin L₁ → Fin L₂ → ℂ) (u₁ u₂ : ℤ) : ℂ :=
  ACCF2 L₁ L₂ C C u₁ u₂

def IsZCAP (q L₁ L₂ Z₁ Z₂ : ℕ) (c d : Fin L₁ → Fin L₂ → ZMod q) : Prop :=
  AACF2 L₁ L₂ (arrC q L₁ L₂ c) 0 0 + AACF2 L₁ L₂ (arrC q L₁ L₂ d) 0 0
      = 2 * (L₁ : ℂ) * (L₂ : ℂ) ∧
  ∀ u₁ u₂ : ℤ, |(u₁ : ℤ)| < (Z₁ : ℤ) → |(u₂ : ℤ)| < (Z₂ : ℤ) → (u₁, u₂) ≠ (0, 0) →
    AACF2 L₁ L₂ (arrC q L₁ L₂ c) u₁ u₂ + AACF2 L₁ L₂ (arrC q L₁ L₂ d) u₁ u₂ = 0

def IsGCAP (q L₁ L₂ : ℕ) (c d : Fin L₁ → Fin L₂ → ZMod q) : Prop :=
  IsZCAP q L₁ L₂ L₁ L₂ c d

def revSeq (q L : ℕ) (d : Fin L → ZMod q) : Fin L → ZMod q :=
  fun i => d ⟨L - 1 - i.val, by have := i.isLt; omega⟩

def sArr (q L₁ L₂ : ℕ) (a b : Fin L₁ → ZMod 2) (c d : Fin L₂ → ZMod q) :
    Fin L₁ → Fin L₂ → ZMod q :=
  fun i g => c g - (revSeq q L₂ d g + c g) * ((((a i).val + (b i).val) % 2 : ℕ) : ZMod q) +
    ((q / 2 : ℕ) : ZMod q) * ((a i).val : ZMod q)

def tArr (q L₁ L₂ : ℕ) (a b : Fin L₁ → ZMod 2) (c d : Fin L₂ → ZMod q) :
    Fin L₁ → Fin L₂ → ZMod q :=
  fun i g => d g - (revSeq q L₂ d g + c g) * ((((a i).val + (b i).val) % 2 : ℕ) : ZMod q) +
    ((q / 2 : ℕ) : ZMod q) * ((a i).val : ZMod q)

def claim_1 : Prop :=
  ∀ (q L₁ Z₁ L₂ Z₂ N : ℕ), 0 < q → Even q → N = L₁ * L₂ →
    ∀ (a b : Fin L₁ → ZMod 2) (c d : Fin L₂ → ZMod q),
      IsZCP 2 L₁ Z₁ a b → IsZCP q L₂ Z₂ c d →
      IsZCAP q L₁ L₂ Z₁ Z₂ (sArr q L₁ L₂ a b c d) (tArr q L₁ L₂ a b c d) ∧
      (L₁ = Z₁ → L₂ = Z₂ →
        IsGCAP q L₁ L₂ (sArr q L₁ L₂ a b c d) (tArr q L₁ L₂ a b c d))

end Audit.A3775s6
