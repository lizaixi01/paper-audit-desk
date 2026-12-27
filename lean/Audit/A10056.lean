import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10056

noncomputable def vecWt {F : Type} [Field F] {n : ℕ} (v : Fin n → F) : ℕ :=
  letI : DecidableEq F := Classical.decEq F
  (Finset.univ.filter (fun i : Fin n => v i ≠ 0)).card

def vecCovers {F : Type} [Field F] {n : ℕ} (b a : Fin n → F) : Prop :=
  ∀ i : Fin n, b i ≠ 0 → a i ≠ 0

def isMinimalCode {F : Type} [Field F] {n : ℕ} (C : Submodule F (Fin n → F)) : Prop :=
  ∀ u ∈ C, ∀ v ∈ C, vecCovers v u → ∃ a : F, v = a • u

def krawtchouk (q t x m : ℕ) : ℤ :=
  ∑ j ∈ Finset.range (t + 1),
    (-1 : ℤ) ^ j * ((q : ℤ) - 1) ^ (t - j) * (Nat.choose x j : ℤ) * (Nat.choose (m - x) (t - j) : ℤ)

def intChoose (n : ℕ) (k : ℤ) : ℤ :=
  if k < 0 then 0 else (Nat.choose n k.toNat : ℤ)

def claim_1 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] (n : ℕ) (C : Submodule F (Fin n → F)) (wmin wmax : ℕ),
    (∃ c ∈ C, c ≠ 0 ∧ vecWt c = wmin) →
    (∃ c ∈ C, c ≠ 0 ∧ vecWt c = wmax) →
    (∀ c ∈ C, c ≠ 0 → wmin ≤ vecWt c ∧ vecWt c ≤ wmax) →
    (Fintype.card F - 1) * wmax < Fintype.card F * wmin →
    isMinimalCode C

-- [REPAIR] implicit_convention: retain the unqualified range forall t : Nat in item (2) by using integer binomial coefficient intChoose (zero for negative lower index) and integer exponent zpow in Q so t = 0 evaluates faithfully without Nat subtraction truncation
def claim_2 : Prop :=
  ∀ (q m : ℕ), 0 < q → 0 < m →
    (∀ t : ℕ, krawtchouk q t 0 m = ((q : ℤ) - 1) ^ t * (Nat.choose m t : ℤ)) ∧
    (∀ t : ℕ,
      (krawtchouk q t 1 m : ℚ) =
        ((q : ℚ) - 1) ^ (t : ℤ) * (intChoose (m - 1) (t : ℤ) : ℚ) -
        ((q : ℚ) - 1) ^ ((t : ℤ) - 1) * (intChoose (m - 1) ((t : ℤ) - 1) : ℚ)) ∧
    (∀ t : ℕ, krawtchouk q t m m = (-1 : ℤ) ^ t * (Nat.choose m t : ℤ)) ∧
    (∀ x t : ℕ, x ≤ m → t ≤ m →
      ((q : ℤ) - 1) * ((m : ℤ) - (x : ℤ)) * krawtchouk q t (x + 1) m -
      ((x : ℤ) + ((q : ℤ) - 1) * ((m : ℤ) - (x : ℤ)) - (q : ℤ) * (t : ℤ)) * krawtchouk q t x m +
      (x : ℤ) * krawtchouk q t (x - 1) m = 0) ∧
    (∀ x t : ℕ, x ≤ m → t ≤ m →
      ((q : ℤ) - 1) ^ x * (Nat.choose m x : ℤ) * krawtchouk q t x m =
      ((q : ℤ) - 1) ^ t * (Nat.choose m t : ℤ) * krawtchouk q x t m)

def claim_3 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] (n : ℕ) (C : Submodule F (Fin n → F)) (w1 w2 : ℕ),
    0 < w1 → w1 < w2 → w2 < n →
    (∃ c ∈ C, c ≠ 0 ∧ vecWt c = w1) →
    (∃ c ∈ C, c ≠ 0 ∧ vecWt c = w2) →
    (∀ c ∈ C, c ≠ 0 → vecWt c = w1 ∨ vecWt c = w2) →
    (∀ j : ℕ, 2 ≤ j → j ≤ Fintype.card F → j * w1 ≠ (j - 1) * w2) →
    isMinimalCode C

end Audit.A10056
