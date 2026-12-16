import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3351s3

noncomputable def xi (q : ℕ) : ℂ :=
  Complex.exp (Complex.I * 2 * (Real.pi : ℂ) / (q : ℂ))

def entry (q L : ℕ) (a : Fin L → ZMod q) (i : ℕ) : ZMod q :=
  if h : i < L then a ⟨i, h⟩ else 0

noncomputable def seqACCF (q L : ℕ) (a b : Fin L → ZMod q) (tau : ℤ) : ℂ :=
  if 0 ≤ tau ∧ tau ≤ (L : ℤ) - 1 then
    ∑ i ∈ Finset.range (L - tau.toNat),
      xi q ^ ((entry q L a i - entry q L b (i + tau.toNat)).val)
  else if 1 - (L : ℤ) ≤ tau ∧ tau ≤ -1 then
    ∑ i ∈ Finset.range (L - (-tau).toNat),
      xi q ^ ((entry q L a (i + (-tau).toNat) - entry q L b i).val)
  else
    0

noncomputable def setACCF (q N L : ℕ) (A B : Fin N → Fin L → ZMod q) (tau : ℤ) : ℂ :=
  ∑ n : Fin N, seqACCF q L (A n) (B n) tau

def IsZCCS (q M N L Z : ℕ)
    (Fam : Fin M → Fin N → Fin L → ZMod q) : Prop :=
  (∀ i : Fin M, setACCF q N L (Fam i) (Fam i) 0 = (N * L : ℂ)) ∧
  (∀ i : Fin M, ∀ tau : ℤ, 1 ≤ |tau| → |tau| ≤ (Z : ℤ) - 1 →
    setACCF q N L (Fam i) (Fam i) tau = 0) ∧
  (∀ i j : Fin M, ∀ tau : ℤ, i ≠ j → |tau| ≤ (Z : ℤ) - 1 →
    setACCF q N L (Fam i) (Fam j) tau = 0)

def IsOptimal (M N L Z : ℕ) : Prop :=
  M = N * (L / Z)

def claim_1 : Prop :=
  ∀ (q M N L Z : ℕ) (Fam : Fin M → Fin N → Fin L → ZMod q),
    IsZCCS q M N L Z Fam →
      M ≤ N * (L / Z) ∧ (M = N * (L / Z) → IsOptimal M N L Z)

end Audit.A3351s3
