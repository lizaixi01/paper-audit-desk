import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3489s6

def Ck (s : ℕ → ℤ) (N k : ℕ) : ℤ :=
  ∑ i ∈ Finset.range (N - k), s i * s (i + k)

def bk (N k : ℕ) : ℤ :=
  ((N - k) % 2 : ℤ)

def fhat (N m k : ℕ) : ℤ :=
  if (k : ℤ) ≥ (N : ℤ) - (m : ℤ) then 0
  else if (N : ℤ) ≤ 2 * (k : ℤ) then 2 * ((N : ℤ) - (m : ℤ) - (k : ℤ))
  else (N : ℤ) - 2 * (m : ℤ)

noncomputable def minFreeAbs (N m k : ℕ) (s : ℕ → ℤ) : ℤ :=
  sInf {x : ℤ | ∃ t : ℕ → ℤ,
    (∀ i, i < N → t i = 1 ∨ t i = -1) ∧
    (∀ i, i < N → i < m ∨ N - m ≤ i → t i = s i) ∧
    x = |Ck t N k|}

def claim_1 : Prop :=
  ∀ (N m k : ℕ) (s : ℕ → ℤ),
    2 * m ≤ N →
    k < N →
    (∀ i, i < N → s i = 1 ∨ s i = -1) →
    max (bk N k) (|Ck s N k| - 2 * fhat N m k) ≤ minFreeAbs N m k s

end Audit.A3489s6
