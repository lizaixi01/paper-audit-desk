import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3351s3

/-- The q-th root of unity ξ = e^{2πi/q}. -/
noncomputable def rootOfUnity (q : ℕ) (x : ZMod q) : ℂ :=
  Complex.exp (Complex.I * (2 * Real.pi * (x.val : ℂ) / (q : ℂ)))

/-- Aperiodic cross-correlation function of two length-L q-ary sequences
    (sequences are represented as functions ℕ → ZMod q). -/
noncomputable def corr (q L : ℕ) (a b : ℕ → ZMod q) (τ : ℤ) : ℂ :=
  if 0 ≤ τ then
    ∑ i ∈ Finset.range L,
      if (i : ℤ) + τ < (L : ℤ) then
        rootOfUnity q (a i - b ((i : ℤ) + τ).toNat)
      else 0
  else if 1 - (L : ℤ) ≤ τ ∧ τ ≤ -1 then
    ∑ i ∈ Finset.range L,
      if 0 ≤ (i : ℤ) + τ then
        rootOfUnity q (a ((i : ℤ) + τ).toNat - b i)
      else 0
  else 0

/-- Aperiodic cross-correlation between two (N,L) sequence sets. -/
noncomputable def corrSet (q N L : ℕ) (A B : Fin N → ℕ → ZMod q) (τ : ℤ) : ℂ :=
  ∑ n : Fin N, corr q L (A n) (B n) τ

/-- A family S of M matrices, each of size N × L, is an (M,N,L,Z)-ZCCS. -/
def IsZCCS (q M N L Z : ℕ) (S : Fin M → Fin N → ℕ → ZMod q) : Prop :=
  ∀ i j : Fin M, ∀ τ : ℤ,
    (i = j ∧ τ = 0 → corrSet q N L (S i) (S j) τ = ((N * L : ℕ) : ℂ)) ∧
    (i = j ∧ 1 ≤ τ.natAbs ∧ τ.natAbs ≤ Z - 1 → corrSet q N L (S i) (S j) τ = 0) ∧
    (i ≠ j ∧ τ.natAbs ≤ Z - 1 → corrSet q N L (S i) (S j) τ = 0)

def claim_1 : Prop :=
  ∀ (q M N L Z : ℕ) (S : Fin M → Fin N → ℕ → ZMod q),
    IsZCCS q M N L Z S → (M : ℤ) ≤ (N * (L / Z) : ℕ)

end Audit.A3351s3
