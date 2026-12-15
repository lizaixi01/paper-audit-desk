import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3489s12

def isBinarySeq (N : ℕ) (s : ℕ → ℤ) : Prop :=
  ∀ i : ℕ, 1 ≤ i → i ≤ N → s i = 1 ∨ s i = -1

def autocorr (N : ℕ) (s : ℕ → ℤ) (k : ℕ) : ℤ :=
  Finset.sum (Finset.Icc 1 (N - k)) (fun i => s i * s (i + k))

def bVal (N k : ℕ) : ℤ :=
  ((N : ℤ) - (k : ℤ)) % 2

def fVal (N m k : ℕ) : ℤ :=
  ((N : ℤ) - (k : ℤ)) - 2 * max ((m : ℤ) - (k : ℤ)) 0 - max ((k : ℤ) - (N : ℤ) + 2 * (m : ℤ)) 0

def mod4Sym (x : ℤ) : ℤ :=
  let r := x % 4
  if r = 3 then -1 else r

def isFixed (N m i : ℕ) : Bool :=
  decide (i ≤ m ∨ N - m < i)

def ck (N m : ℕ) (s : ℕ → ℤ) (k : ℕ) : ℤ :=
  Finset.sum (Finset.filter (fun i => isFixed N m i && isFixed N m (i + k)) (Finset.Icc 1 (N - k))) (fun i => s i * s (i + k))

def claim_1 : Prop :=
  ∀ (N m k : ℕ) (s : ℕ → ℤ),
    isBinarySeq N s →
    2 * m ≤ N →
    1 ≤ k →
    k < N →
    (k ≤ m ∨ (m < k ∧ k < N - m)) →
    |autocorr N s k| ≥
      if k ≤ m then
        max |mod4Sym ((N : ℤ) - autocorr N s (N - k))| (|ck N m s k| - fVal N m k)
      else
        max (bVal N k) (|ck N m s k| - fVal N m k)

end Audit.A3489s12
