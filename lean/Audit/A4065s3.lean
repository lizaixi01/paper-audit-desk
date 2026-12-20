import Mathlib.Algebra.Field.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4065s3

variable {F : Type} [Field F] {n : ℕ}

-- The displayed multiplier uses addition as printed.
noncomputable def columnFactor (m : ℕ) (a : Fin n → F) (i : Fin n) : F :=
  ∑ j ∈ Finset.univ.erase i, ((a i - a j)⁻¹) ^ (2 ^ (m - 1) : ℕ)

def words (k t : ℕ) (a v : Fin n → F) (η : F) (x : Fin n → F) : Prop :=
  ∃ c : Fin k → F, ∃ h : Fin k, h.val = k - t ∧
    ∀ i, x i = v i * ((∑ j, c j * a i ^ j.val) + η * c h * a i ^ (k - 1 + t))

def dual (C : (Fin n → F) → Prop) (y : Fin n → F) : Prop :=
  ∀ x, C x → (∑ i, x i * y i) = 0

noncomputable def wt (x : Fin n → F) : ℕ := by
  classical
  exact (Finset.univ.filter fun i => x i ≠ 0).card

def distance (C : (Fin n → F) → Prop) (d : ℕ) : Prop :=
  (∃ x, C x ∧ x ≠ 0 ∧ wt x = d) ∧ (∀ x, C x → x ≠ 0 → d ≤ wt x)

-- In a finite field the roots of X^(2^s) - X enumerate the subfield.
def claim_1 : Prop :=
  ∀ (s m t : ℕ), 0 < s → 0 < m → 0 < t → s ∣ m → t + 2 ≤ 2^(s-1) →
  ∀ (F : Type) [Field F] [Fintype F], Fintype.card F = 2^m →
  ∀ (a : Fin (2^s) → F) (η : F), Function.Injective a →
  (∀ x : F, (∃ i, a i = x) ↔ x ^ (2^s : ℕ) = x) → η ≠ 0 →
  let v := columnFactor m a
  let C := words (2^(s-1)) t a v η
  (∀ i, v i ≠ 0) ∧ (∀ x, C x ↔ dual C x) ∧
  -- Use δ for the Singleton defect to separate it from the field exponent.
  ∃ d δ : ℕ, δ ≤ t ∧ d + δ + 2^(s-1) = 2^s + 1 ∧ distance C d ∧ distance (dual C) d

end Audit.A4065s3
