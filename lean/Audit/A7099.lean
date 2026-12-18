import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A7099

noncomputable def vecWt {F : Type} [Field F] {n : ℕ} (v : Fin n → F) : ℕ :=
  letI : DecidableEq F := Classical.decEq F
  (Finset.univ.filter (fun i : Fin n => v i ≠ 0)).card

def vecCovers {F : Type} [Field F] {n : ℕ} (b a : Fin n → F) : Prop :=
  ∀ i : Fin n, b i ≠ 0 → a i ≠ 0

def isMinimalCode {F : Type} [Field F] {n : ℕ} (C : Submodule F (Fin n → F)) : Prop :=
  ∀ u ∈ C, ∀ v ∈ C, vecCovers v u → ∃ a : F, v = a • u

def IsMinWeight {F : Type} [Field F] {n : ℕ} (C : Submodule F (Fin n → F)) (w : ℕ) : Prop :=
  (∃ c ∈ C, c ≠ 0 ∧ vecWt c = w) ∧ ∀ c ∈ C, c ≠ 0 → w ≤ vecWt c

def IsMaxWeight {F : Type} [Field F] {n : ℕ} (C : Submodule F (Fin n → F)) (w : ℕ) : Prop :=
  (∃ c ∈ C, c ≠ 0 ∧ vecWt c = w) ∧ ∀ c ∈ C, c ≠ 0 → vecWt c ≤ w

def krawtchouk (q t x m : ℕ) : ℤ :=
  ∑ j ∈ Finset.range (t + 1),
    (-1 : ℤ) ^ j * ((q : ℤ) - 1) ^ (t - j) * (Nat.choose x j : ℤ) * (Nat.choose (m - x) (t - j) : ℤ)

def claim_1 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] (n : ℕ) (C : Submodule F (Fin n → F)) (wmin wmax : ℕ),
    IsMinWeight C wmin → IsMaxWeight C wmax →
    (wmin : ℚ) / (wmax : ℚ) > ((Fintype.card F : ℚ) - 1) / (Fintype.card F : ℚ) →
    isMinimalCode C

def claim_2 : Prop :=
  ∀ (q m : ℕ), 0 < q → 0 < m →
    (∀ t : ℕ, krawtchouk q t 0 m = ((q : ℤ) - 1) ^ t * (Nat.choose m t : ℤ)) ∧
    (∀ t : ℕ,
      krawtchouk q t 1 m =
        ((q : ℤ) - 1) ^ t * (Nat.choose (m - 1) t : ℤ) -
          (if t = 0 then 0 else ((q : ℤ) - 1) ^ (t - 1) * (Nat.choose (m - 1) (t - 1) : ℤ))) ∧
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
    (∀ c ∈ C, c ≠ 0 → vecWt c = w1 ∨ vecWt c = w2) →
    (∃ c ∈ C, c ≠ 0 ∧ vecWt c = w1) →
    (∃ c ∈ C, c ≠ 0 ∧ vecWt c = w2) →
    (∀ j : ℕ, 2 ≤ j → j ≤ Fintype.card F → j * w1 ≠ (j - 1) * w2) →
    isMinimalCode C

end Audit.A7099
