import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10055

def isCycCosetSize (p m i l : ℕ) : Prop :=
  0 < l ∧ p ^ l * i ≡ i [MOD (p ^ m - 1)] ∧
    ∀ k : ℕ, 0 < k → k < l → ¬ (p ^ k * i ≡ i [MOD (p ^ m - 1)])

def inCycCoset (p m i j : ℕ) : Prop :=
  ∃ s : ℕ, p ^ s * i ≡ j [MOD (p ^ m - 1)]

def inTernaryCode {F : Type} [Field F] (α : Fˣ) (e : ℤ) {n : ℕ} (c : Fin n → ZMod 3) : Prop :=
  (∑ j : Fin n, ((c j).val : F) * (α : F) ^ j.1 = 0) ∧
    (∑ j : Fin n, ((c j).val : F) * ((α ^ e : Fˣ) : F) ^ j.1 = 0)

def hammingWeight {n : ℕ} (c : Fin n → ZMod 3) : ℕ :=
  (Finset.univ.filter (fun j : Fin n => c j ≠ 0)).card

def hasMinDistFour {F : Type} [Field F] (α : Fˣ) (e : ℤ) (m : ℕ) : Prop :=
  (∀ c : Fin (3 ^ m - 1) → ZMod 3, inTernaryCode α e c → c ≠ 0 → 4 ≤ hammingWeight c) ∧
    (∃ c : Fin (3 ^ m - 1) → ZMod 3, inTernaryCode α e c ∧ c ≠ 0 ∧ hammingWeight c = 4)

def hasCodeParams {F : Type} [Field F] (α : Fˣ) (e : ℤ) (m : ℕ) : Prop :=
  (∃ S : Submodule (ZMod 3) (Fin (3 ^ m - 1) → ZMod 3),
    (∀ c, c ∈ S ↔ inTernaryCode α e c) ∧
    Module.finrank (ZMod 3) S = 3 ^ m - 1 - 2 * m) ∧
  hasMinDistFour α e m

def isSpherePackingOptimal (m : ℕ) : Prop :=
  ∀ C' : Submodule (ZMod 3) (Fin (3 ^ m - 1) → ZMod 3),
    Module.finrank (ZMod 3) C' = 3 ^ m - 1 - 2 * m →
    ∃ c ∈ C', c ≠ 0 ∧ hammingWeight c ≤ 4

-- [REPAIR] implicit_domain_guard: per Section 2 L56 defining p-cyclotomic cosets C_i only for 0 <= i <= n-1 = 3^m-2, tighten L77 range 1 <= e <= 3^m-1 to 1 <= e <= 3^m-2; for m >= 2 the hypothesis |C_e| = m already excludes e = 3^m-1 since |C_{3^m-1}| = 1, so this only excludes the out-of-domain degenerate case m = 1, e = 2 (where e = 0 mod 2 and code length n = 2 < 4)
def claim_1 : Prop :=
  ∀ (m e : ℕ), 0 < m → 1 ≤ e → e ≤ 3 ^ m - 2 →
    ¬ inCycCoset 3 m 1 e → isCycCosetSize 3 m e m →
      ∀ (F : Type) [Field F] [Fintype F], Fintype.card F = 3 ^ m →
        ∀ (α : Fˣ), (∀ u : Fˣ, u ∈ Subgroup.zpowers α) →
          (hasCodeParams α (e : ℤ) m ↔
            (Even e ∧
              (∀ x : F, (x + 1) ^ e + x ^ e + 1 = 0 ↔ x = 1) ∧
              (∀ x : F, (x + 1) ^ e - x ^ e - 1 = 0 ↔ x = 0)))

def claim_2 : Prop :=
  ∀ (m h : ℕ), Nat.Prime m → 5 ≤ m → h ≤ m - 1 →
    ((m ≠ 5 ∧ 2 * h = m + 3) ∨ (2 * h = m - 3) ∨ (m % 3 = 2 ∧ 3 * h = m + 1)) →
      let e := (3 ^ (m - 1) - 1) / 2 + 3 ^ h + 1
      ∀ (F : Type) [Field F] [Fintype F], Fintype.card F = 3 ^ m →
        ∀ (α : Fˣ), (∀ u : Fˣ, u ∈ Subgroup.zpowers α) →
          hasCodeParams α (e : ℤ) m ∧ isSpherePackingOptimal m

-- [REPAIR] implicit_domain_guard: per standing conventions L48 (1 <= e <= 3^m-1), L466 (even e > 0), and Lemma 2.3 (0 <= e <= 3^m-2) cited in the proof L480, add 3 <= m so e = (3^m-1)/2 - 3 >= 10 > 0 and n = 3^m-1 >= 26 >= 4 (excludes only the degenerate out-of-domain case m = 1 where e = -2 and n = 2 < 4)
def claim_3 : Prop :=
  ∀ (m : ℕ), Odd m → 3 ≤ m →
    let e : ℤ := (((3 ^ m - 1) / 2 : ℕ) : ℤ) - 3
    ∀ (F : Type) [Field F] [Fintype F], Fintype.card F = 3 ^ m →
      ∀ (α : Fˣ), (∀ u : Fˣ, u ∈ Subgroup.zpowers α) →
        hasCodeParams α e m

def claim_4 : Prop :=
  ∀ (m e : ℕ), Odd m → 7 ≤ m → ¬ (9 ∣ m) → ¬ (5 ∣ m) →
    1 ≤ e → e ≤ 3 ^ m - 2 → 11 * e ≡ 2 [MOD (3 ^ m - 1)] →
      ∀ (F : Type) [Field F] [Fintype F], Fintype.card F = 3 ^ m →
        ∀ (α : Fˣ), (∀ u : Fˣ, u ∈ Subgroup.zpowers α) →
          hasCodeParams α (e : ℤ) m

end Audit.A10055
