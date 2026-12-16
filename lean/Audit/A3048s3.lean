import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3048s3

def IsToeplitzMatrix {n : ℕ} (T : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  ∃ t : ℤ → ℂ, ∀ i j : Fin n, T i j = t ((j : ℤ) - (i : ℤ))

def IsCirculantMatrix {m : ℕ} (C : Matrix (Fin m) (Fin m) ℂ) : Prop :=
  ∃ t : ℤ → ℂ,
    (∀ k : ℤ, t (k + (m : ℤ)) = t k) ∧
    (∀ i j : Fin m, C i j = t ((j : ℤ) - (i : ℤ)))

def UpperLeftCompression {m n : ℕ} (h : n ≤ m)
    (C : Matrix (Fin m) (Fin m) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  fun i j => C (Fin.castLE h i) (Fin.castLE h j)

def claim_1 : Prop :=
  ∀ (n m : ℕ) (hm : 0 < n) (hmn : 2 * n - 1 ≤ m)
    (T : Matrix (Fin n) (Fin n) ℂ),
    IsToeplitzMatrix T →
      ∃ C : Matrix (Fin m) (Fin m) ℂ,
        IsCirculantMatrix C ∧ T = UpperLeftCompression (by omega : n ≤ m) C

end Audit.A3048s3
