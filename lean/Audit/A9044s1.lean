import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A9044s1

noncomputable def rootOfUnity (q : ℕ) : ℂ :=
  Complex.exp (Complex.I * (2 * Real.pi / (q : ℂ)))

noncomputable def accf (q L : ℕ) (a b : Fin L → ZMod q) (tau : ℤ) : ℂ :=
  if h1 : 0 ≤ tau ∧ tau < (L : ℤ) then
    ∑ i : Fin (L - tau.toNat),
      (rootOfUnity q) ^
        (((a ⟨i.1, by omega⟩).val : ℤ) - ((b ⟨i.1 + tau.toNat, by omega⟩).val : ℤ))
  else if h2 : -(L : ℤ) < tau ∧ tau < 0 then
    ∑ i : Fin (L - (-tau).toNat),
      (rootOfUnity q) ^
        (((a ⟨i.1 + (-tau).toNat, by omega⟩).val : ℤ) - ((b ⟨i.1, by omega⟩).val : ℤ))
  else
    0

noncomputable def ssAccf (q N L : ℕ) (A B : Fin N → Fin L → ZMod q) (tau : ℤ) : ℂ :=
  ∑ n : Fin N, accf q L (A n) (B n) tau

def IsZCCS (q M N L Z : ℕ) (A : Fin M → Fin N → Fin L → ZMod q) : Prop :=
  (∀ i : Fin M, ssAccf q N L (A i) (A i) 0 = ((N * L : ℕ) : ℂ)) ∧
  (∀ i : Fin M, ∀ tau : ℤ, 1 ≤ |tau| → |tau| < (Z : ℤ) → ssAccf q N L (A i) (A i) tau = 0) ∧
  (∀ i j : Fin M, i ≠ j → ∀ tau : ℤ, |tau| < (Z : ℤ) → ssAccf q N L (A i) (A j) tau = 0)

def IsMOCSS (q M N L : ℕ) (A : Fin M → Fin N → Fin L → ZMod q) : Prop :=
  IsZCCS q M N L L A

def claim_1 : Prop :=
  ∀ (q M N L : ℕ), 0 < q → 0 < N → 0 < L →
    ∀ (A : Fin M → Fin N → Fin L → ZMod q),
      IsMOCSS q M N L A → M ≤ N

end Audit.A9044s1
