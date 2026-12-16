import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2892s57

inductive M24Class where
  | c1A : M24Class
  | c5A : M24Class
  | c15A : M24Class
  | c15B : M24Class
deriving DecidableEq

def wIndex : M24Class → ℤ
  | M24Class.c1A => 24
  | M24Class.c5A => 4
  | M24Class.c15A => 1
  | M24Class.c15B => 1

def eta3Coeff (k : ℕ) : ℤ :=
  Finset.sum (Finset.range (k + 1)) (fun j => if j * (j + 1) / 2 = k then (-1 : ℤ) ^ j * (2 * (j : ℤ) + 1) else 0)

def sectionSet : Finset M24Class :=
  {M24Class.c5A, M24Class.c15A, M24Class.c15B}

def claim_1 : Prop :=
  ∀ H : ℕ → M24Class → ℤ,
  ∀ f : M24Class → ℕ → ℚ,
  (∀ g : M24Class, ∀ n : ℕ,
    f g n = - Finset.sum (Finset.range (n + 1)) (fun i => (eta3Coeff (n - i) : ℚ) * ((H i g : ℚ) - (wIndex g : ℚ) / 24 * (H i M24Class.c1A : ℚ)))) →
  (f M24Class.c15A = f M24Class.c15B) →
  (∀ l : ℕ, ∃ m : ℤ, f M24Class.c5A l - 4 * f M24Class.c15A l = (m : ℚ) * 3) →
  sectionSet = {M24Class.c5A, M24Class.c15A, M24Class.c15B} ∧
  f M24Class.c15A = f M24Class.c15B ∧
  (∀ l : ℕ, ∃ m : ℤ, f M24Class.c5A l - 4 * f M24Class.c15A l = (m : ℚ) * 3) ∧
  (∀ n : ℕ, H n M24Class.c15A = H n M24Class.c15B) ∧
  (∀ n : ℕ, Int.ModEq 5 (H n M24Class.c5A) (H n M24Class.c15A))

end Audit.A2892s57
