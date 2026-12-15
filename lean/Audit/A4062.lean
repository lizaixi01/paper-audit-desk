import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4062

/-- η：论文的二次特征。η(0)=0，非零平方为 1，非平方为 -1。 -/
def eta {K : Type} [Field K] [Fintype K] [DecidableEq K] (x : K) : ℤ :=
  if x = 0 then 0 else if ∃ r : K, x = r * r then 1 else -1

/-- _cω_i = #{b : #{x : (x+1)^d - c x^d = b} = i}（论文 c-DDT 在 a = 1 那一行，F(x) = x^d）。 -/
def cOmega {K : Type} [Field K] [Fintype K] [DecidableEq K] (c : K) (d i : ℕ) : ℕ :=
  (Finset.univ.filter (fun b : K =>
    (Finset.univ.filter (fun x : K => (x + 1) ^ d - c * x ^ d = b)).card = i)).card

/-- a_{p^n}^{(c)} = #E(F) - (|F| + 1)，E : y^2 = x(x-1)(x-c^2)，#E = 仿射点数 + 1（无穷远点）。 -/
def aTrace {K : Type} [Field K] [Fintype K] [DecidableEq K] (c : K) : ℤ :=
  ((Finset.univ.filter (fun xy : K × K =>
      xy.2 ^ 2 = xy.1 * (xy.1 - 1) * (xy.1 - c ^ 2))).card + 1 : ℤ)
    - ((Fintype.card K : ℤ) + 1)

/-- (a+bc)^n + (a-bc)^n，c 读成复数 i：Re((a+bi)^n + (a-bi)^n)。 -/
noncomputable def specSum (a b : ℤ) (n : ℕ) : ℝ :=
  (((a : ℂ) + (b : ℂ) * Complex.I) ^ n + ((a : ℂ) - (b : ℂ) * Complex.I) ^ n).re

/-- Theorem 2.2 (c = -1). -/
def claim_2 : Prop :=
  ∀ (p n : ℕ) (K : Type) [Field K] [Fintype K] [DecidableEq K],
    Nat.Prime p → Odd p → 1 ≤ n → Fintype.card K = p ^ n →
    (eta (-1 : K) = 1 →
      (cOmega (-1 : K) ((p ^ n + 1) / 2) 0 : ℚ) = ((p : ℚ) ^ n - 1) / 2 ∧
      (cOmega (-1 : K) ((p ^ n + 1) / 2) 1 : ℚ) = ((p : ℚ) ^ n - 3) / 2 ∧
      cOmega (-1 : K) ((p ^ n + 1) / 2) ((p ^ n + 3) / 4) = 2) ∧
    (eta (-1 : K) = -1 →
      (cOmega (-1 : K) ((p ^ n + 1) / 2) 0 : ℚ) = (3 * (p : ℚ) ^ n - 5) / 4 ∧
      (cOmega (-1 : K) ((p ^ n + 1) / 2) 2 : ℚ) = ((p : ℚ) ^ n - 3) / 4 ∧
      cOmega (-1 : K) ((p ^ n + 1) / 2) ((p ^ n + 1) / 4) = 1 ∧
      cOmega (-1 : K) ((p ^ n + 1) / 2) ((p ^ n + 5) / 4) = 1)

/-- Theorem 2.3 (i). -/
def claim_4 : Prop :=
  ∀ (p n : ℕ) (K : Type) [Field K] [Fintype K] [DecidableEq K],
    Nat.Prime p → Odd p → 1 ≤ n → Fintype.card K = p ^ n →
    ∀ c : K, c ≠ 0 → c ≠ 1 → c ≠ -1 → eta (-1 : K) = 1 →
    eta (1 - c ^ 2) = 1 →
      (cOmega c ((p ^ n + 1) / 2) 0 : ℚ) = (1 / 8) * ((p : ℚ) ^ n + (aTrace c : ℚ) + 5) ∧
      (cOmega c ((p ^ n + 1) / 2) 1 : ℚ) = (1 / 4) * (3 * (p : ℚ) ^ n - (aTrace c : ℚ) - 5) ∧
      (cOmega c ((p ^ n + 1) / 2) 2 : ℚ) = (1 / 8) * ((p : ℚ) ^ n + (aTrace c : ℚ) + 5)

/-- Theorem 2.3 (ii). -/
def claim_5 : Prop :=
  ∀ (p n : ℕ) (K : Type) [Field K] [Fintype K] [DecidableEq K],
    Nat.Prime p → Odd p → 1 ≤ n → Fintype.card K = p ^ n →
    ∀ c : K, c ≠ 0 → c ≠ 1 → c ≠ -1 → eta (-1 : K) = 1 →
    eta (1 - c) = 1 → eta (1 + c) = -1 →
      (cOmega c ((p ^ n + 1) / 2) 1 : ℚ) = (1 / 4) * ((p : ℚ) ^ n + (aTrace c : ℚ) + 1) +
        (if eta (2 : K) = 1 ∧ eta c = 1 then 2 else if eta c = -1 then 1 else 0) ∧
      (cOmega c ((p ^ n + 1) / 2) 2 : ℚ) = (1 / 4) * ((p : ℚ) ^ n - (aTrace c : ℚ) - 7) ∧
      (cOmega c ((p ^ n + 1) / 2) 3 : ℚ) = (if eta c = -1 then 1 else 0) ∧
      (cOmega c ((p ^ n + 1) / 2) 4 : ℚ) = (1 / 16) * ((p : ℚ) ^ n + (aTrace c : ℚ) - 3 -
        4 * (eta (2 : K) : ℚ) * (1 + (eta c : ℚ))) ∧
      (cOmega c ((p ^ n + 1) / 2) 0 : ℚ) = (p : ℚ) ^ n -
        ((cOmega c ((p ^ n + 1) / 2) 1 : ℚ) + (cOmega c ((p ^ n + 1) / 2) 2 : ℚ) +
         (cOmega c ((p ^ n + 1) / 2) 3 : ℚ) + (cOmega c ((p ^ n + 1) / 2) 4 : ℚ))

/-- Theorem 2.3 (iii). -/
def claim_6 : Prop :=
  ∀ (p n : ℕ) (K : Type) [Field K] [Fintype K] [DecidableEq K],
    Nat.Prime p → Odd p → 1 ≤ n → Fintype.card K = p ^ n →
    ∀ c : K, c ≠ 0 → c ≠ 1 → c ≠ -1 → eta (-1 : K) = 1 →
    eta (1 - c) = -1 → eta (1 + c) = 1 →
      (cOmega c ((p ^ n + 1) / 2) 1 : ℚ) = (1 / 4) * ((p : ℚ) ^ n + (aTrace c : ℚ) + 1) +
        (if eta (2 : K) = 1 ∧ eta c = 1 then 0 else if eta c = -1 then 1 else 2) ∧
      (cOmega c ((p ^ n + 1) / 2) 2 : ℚ) = (1 / 4) * ((p : ℚ) ^ n - (aTrace c : ℚ) - 7) ∧
      (cOmega c ((p ^ n + 1) / 2) 3 : ℚ) =
        (if eta (2 : K) = 1 ∧ eta c = 1 then 2 else if eta c = -1 then 1 else 0) ∧
      (cOmega c ((p ^ n + 1) / 2) 4 : ℚ) = (1 / 16) * ((p : ℚ) ^ n + (aTrace c : ℚ) - 3 +
        4 * (eta (2 : K) : ℚ) * (1 + (eta c : ℚ))) ∧
      (cOmega c ((p ^ n + 1) / 2) 0 : ℚ) = (p : ℚ) ^ n -
        ((cOmega c ((p ^ n + 1) / 2) 1 : ℚ) + (cOmega c ((p ^ n + 1) / 2) 2 : ℚ) +
         (cOmega c ((p ^ n + 1) / 2) 3 : ℚ) + (cOmega c ((p ^ n + 1) / 2) 4 : ℚ))

/-- Theorem 2.4 (i). -/
def claim_7 : Prop :=
  ∀ (p n : ℕ) (K : Type) [Field K] [Fintype K] [DecidableEq K],
    Nat.Prime p → 1 ≤ n → Fintype.card K = p ^ n →
    (p % 4 = 1 ∨ (p % 4 = 3 ∧ Even n)) →
    ∀ c : K, c ^ 2 = -1 →
    Even n → (p % 8 = 3 ∨ p % 8 = 7) →
      (cOmega c ((p ^ n + 1) / 2) 0 : ℚ) = (1 / 8) * ((p : ℚ) ^ n + 2 * (-(p : ℚ)) ^ (n / 2) + 5) ∧
      (cOmega c ((p ^ n + 1) / 2) 1 : ℚ) = (1 / 4) * (3 * (p : ℚ) ^ n - 2 * (-(p : ℚ)) ^ (n / 2) - 5) ∧
      (cOmega c ((p ^ n + 1) / 2) 2 : ℚ) = (1 / 8) * ((p : ℚ) ^ n + 2 * (-(p : ℚ)) ^ (n / 2) + 5)

/-- Theorem 2.4 (ii)(1). -/
def claim_8 : Prop :=
  ∀ (p n : ℕ) (K : Type) [Field K] [Fintype K] [DecidableEq K],
    Nat.Prime p → 1 ≤ n → Fintype.card K = p ^ n →
    (p % 4 = 1 ∨ (p % 4 = 3 ∧ Even n)) →
    ∀ c : K, c ^ 2 = -1 →
    p % 4 = 1 → ∀ a b : ℤ, (p : ℤ) = a ^ 2 + b ^ 2 → Even b → a + b ≡ 1 [ZMOD 4] →
    (p % 8 = 1 ∨ (p % 8 = 5 ∧ Even n)) →
      (cOmega c ((p ^ n + 1) / 2) 0 : ℝ) = (1 / 8) * ((p : ℝ) ^ n + specSum a b n + 5) ∧
      (cOmega c ((p ^ n + 1) / 2) 1 : ℝ) = (1 / 4) * (3 * (p : ℝ) ^ n - specSum a b n - 5) ∧
      (cOmega c ((p ^ n + 1) / 2) 2 : ℝ) = (1 / 8) * ((p : ℝ) ^ n + specSum a b n + 5)

/-- Theorem 2.4 (ii)(2). -/
def claim_9 : Prop :=
  ∀ (p n : ℕ) (K : Type) [Field K] [Fintype K] [DecidableEq K],
    Nat.Prime p → 1 ≤ n → Fintype.card K = p ^ n →
    (p % 4 = 1 ∨ (p % 4 = 3 ∧ Even n)) →
    ∀ c : K, c ^ 2 = -1 →
    p % 4 = 1 → ∀ a b : ℤ, (p : ℤ) = a ^ 2 + b ^ 2 → Even b → a + b ≡ 1 [ZMOD 4] →
    p % 8 = 5 → Odd n →
      (cOmega c ((p ^ n + 1) / 2) 0 : ℝ) = (1 / 16) * (7 * (p : ℝ) ^ n - specSum a b n - 5) ∧
      (cOmega c ((p ^ n + 1) / 2) 1 : ℝ) = (1 / 4) * ((p : ℝ) ^ n + specSum a b n + 5) ∧
      (cOmega c ((p ^ n + 1) / 2) 2 : ℝ) = (1 / 4) * ((p : ℝ) ^ n - specSum a b n - 7) ∧
      cOmega c ((p ^ n + 1) / 2) 3 = 1 ∧
      (cOmega c ((p ^ n + 1) / 2) 4 : ℝ) = (1 / 16) * ((p : ℝ) ^ n + specSum a b n - 3)

/-- Theorem 2.5 (i). -/
def claim_10 : Prop :=
  ∀ (p n : ℕ) (K : Type) [Field K] [Fintype K] [DecidableEq K],
    Nat.Prime p → Odd p → 1 ≤ n → Fintype.card K = p ^ n →
    ∀ c : K, c ≠ 0 → c ≠ 1 → c ≠ -1 → eta (-1 : K) = -1 →
    eta (1 - c ^ 2) = 1 →
      (cOmega c ((p ^ n + 1) / 2) 0 : ℚ) = (1 / 8) * (3 * (p : ℚ) ^ n + (aTrace c : ℚ) - 3) ∧
      (cOmega c ((p ^ n + 1) / 2) 1 : ℚ) = (1 / 4) * ((p : ℚ) ^ n - (aTrace c : ℚ) + 1) ∧
      (cOmega c ((p ^ n + 1) / 2) 2 : ℚ) = (1 / 8) * (3 * (p : ℚ) ^ n + (aTrace c : ℚ) + 1)

/-- Theorem 2.5 (ii). -/
def claim_11 : Prop :=
  ∀ (p n : ℕ) (K : Type) [Field K] [Fintype K] [DecidableEq K],
    Nat.Prime p → Odd p → 1 ≤ n → Fintype.card K = p ^ n →
    ∀ c : K, c ≠ 0 → c ≠ 1 → c ≠ -1 → eta (-1 : K) = -1 →
    eta (1 - c) = 1 → eta (1 + c) = -1 →
      (cOmega c ((p ^ n + 1) / 2) 0 : ℚ) = (1 / 8) * (3 * (p : ℚ) ^ n + (aTrace c : ℚ) - 21) ∧
      (cOmega c ((p ^ n + 1) / 2) 1 : ℚ) = (1 / 4) * ((p : ℚ) ^ n - (aTrace c : ℚ) + 1) ∧
      (cOmega c ((p ^ n + 1) / 2) 2 : ℚ) = (1 / 8) * (3 * (p : ℚ) ^ n + (aTrace c : ℚ) + 19)

/-- Theorem 2.5 (iii). -/
def claim_12 : Prop :=
  ∀ (p n : ℕ) (K : Type) [Field K] [Fintype K] [DecidableEq K],
    Nat.Prime p → Odd p → 1 ≤ n → Fintype.card K = p ^ n →
    ∀ c : K, c ≠ 0 → c ≠ 1 → c ≠ -1 → eta (-1 : K) = -1 →
    eta (1 - c) = -1 → eta (1 + c) = 1 →
      (cOmega c ((p ^ n + 1) / 2) 0 : ℚ) =
        (1 / 8) * (3 * (p : ℚ) ^ n + (aTrace c : ℚ) + 3 + 4 * (eta (2 : K) : ℚ)) ∧
      (cOmega c ((p ^ n + 1) / 2) 1 : ℚ) = (1 / 4) * ((p : ℚ) ^ n - (aTrace c : ℚ) + 1) ∧
      (cOmega c ((p ^ n + 1) / 2) 2 : ℚ) =
        (1 / 8) * (3 * (p : ℚ) ^ n + (aTrace c : ℚ) - 5 - 4 * (eta (2 : K) : ℚ))

instance fact_prime_5 : Fact (Nat.Prime 5) := ⟨by norm_num⟩
instance fact_prime_7 : Fact (Nat.Prime 7) := ⟨by norm_num⟩
instance fact_prime_13 : Fact (Nat.Prime 13) := ⟨by norm_num⟩
instance fact_prime_17 : Fact (Nat.Prime 17) := ⟨by norm_num⟩
instance fact_prime_3 : Fact (Nat.Prime 3) := ⟨by norm_num⟩

theorem refute_claim_2 : ¬ claim_2 := by
  intro h
  have h1 := (h 7 1 (ZMod 7) (by norm_num) (by decide) le_rfl (by simp [ZMod.card])).2
    (by decide)
  have hw : cOmega (-1 : ZMod 7) ((7 ^ 1 + 1) / 2) 2 = 2 := by decide
  have h2 := h1.2.1
  rw [hw] at h2
  norm_num at h2

theorem refute_claim_4 : ¬ claim_4 := by
  intro h
  have h1 := h 13 1 (ZMod 13) (by norm_num) (by decide) le_rfl (by simp [ZMod.card]) 2
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have hw : cOmega (2 : ZMod 13) ((13 ^ 1 + 1) / 2) 0 = 2 := by decide
  have ha : aTrace (2 : ZMod 13) = 2 := by decide
  have h2 := h1.1
  rw [hw, ha] at h2
  norm_num at h2

theorem refute_claim_5 : ¬ claim_5 := by
  intro h
  have h1 := h 5 1 (ZMod 5) (by norm_num) (by decide) le_rfl (by simp [ZMod.card]) 2
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hw : cOmega (2 : ZMod 5) ((5 ^ 1 + 1) / 2) 2 = 0 := by decide
  have ha : aTrace (2 : ZMod 5) = 2 := by decide
  have h2 := h1.2.1
  rw [hw, ha] at h2
  norm_num at h2

theorem refute_claim_6 : ¬ claim_6 := by
  intro h
  have h1 := h 5 1 (ZMod 5) (by norm_num) (by decide) le_rfl (by simp [ZMod.card]) 3
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hw : cOmega (3 : ZMod 5) ((5 ^ 1 + 1) / 2) 2 = 0 := by decide
  have ha : aTrace (3 : ZMod 5) = 2 := by decide
  have h2 := h1.2.1
  rw [hw, ha] at h2
  norm_num at h2

instance fact_irred_F9 : Fact (∀ r : ZMod 3, r ^ 2 ≠ -1 + 0 * r) := ⟨by decide⟩

instance fintype_F9 : Fintype (QuadraticAlgebra (ZMod 3) (-1) 0) :=
  Fintype.ofEquiv _ (QuadraticAlgebra.equivProd (-1 : ZMod 3) 0).symm

theorem refute_claim_7 : ¬ claim_7 := by
  intro h
  have hcard : Fintype.card (QuadraticAlgebra (ZMod 3) (-1) 0) = 3 ^ 2 := by
    rw [Fintype.card_congr (QuadraticAlgebra.equivProd (-1 : ZMod 3) 0)]
    simp [Fintype.card_prod, ZMod.card]
  have h1 := h 3 2 (QuadraticAlgebra (ZMod 3) (-1) 0) (by norm_num) (by norm_num) hcard
    (Or.inr ⟨by norm_num, ⟨1, rfl⟩⟩) ⟨0, 1⟩ (by decide) ⟨1, rfl⟩ (Or.inl (by norm_num))
  have hw : cOmega (⟨0, 1⟩ : QuadraticAlgebra (ZMod 3) (-1) 0) ((3 ^ 2 + 1) / 2) 0 = 2 := by
    decide
  have h2 := h1.1
  rw [hw] at h2
  norm_num at h2

theorem refute_claim_8 : ¬ claim_8 := by
  intro h
  have h1 := h 17 1 (ZMod 17) (by norm_num) le_rfl (by simp [ZMod.card])
    (Or.inl (by norm_num)) 4 (by decide) (by norm_num) 1 4 (by norm_num) ⟨2, by norm_num⟩
    (by decide) (Or.inl (by norm_num))
  have hw : cOmega (4 : ZMod 17) ((17 ^ 1 + 1) / 2) 0 = 2 := by decide
  have hs : specSum 1 4 1 = 2 := by
    simp [specSum]
    norm_num
  have h2 := h1.1
  rw [hw, hs] at h2
  norm_num at h2

theorem refute_claim_9 : ¬ claim_9 := by
  intro h
  have h1 := h 13 1 (ZMod 13) (by norm_num) le_rfl (by simp [ZMod.card])
    (Or.inl (by norm_num)) 5 (by decide) (by norm_num) 3 2 (by norm_num) ⟨1, by norm_num⟩
    (by decide) (by norm_num) ⟨0, by norm_num⟩
  have hw : cOmega (5 : ZMod 13) ((13 ^ 1 + 1) / 2) 2 = 4 := by decide
  have hs : specSum 3 2 1 = 6 := by
    simp [specSum]
    norm_num
  have h2 := h1.2.2.1
  rw [hw, hs] at h2
  norm_num at h2

theorem refute_claim_10 : ¬ claim_10 := by
  intro h
  have h1 := h 7 1 (ZMod 7) (by norm_num) (by decide) le_rfl (by simp [ZMod.card]) 2
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have hw : cOmega (2 : ZMod 7) ((7 ^ 1 + 1) / 2) 0 = 2 := by decide
  have ha : aTrace (2 : ZMod 7) = 0 := by decide
  have h2 := h1.1
  rw [hw, ha] at h2
  norm_num at h2

theorem refute_claim_11 : ¬ claim_11 := by
  intro h
  have h1 := h 7 1 (ZMod 7) (by norm_num) (by decide) le_rfl (by simp [ZMod.card]) 4
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hw : cOmega (4 : ZMod 7) ((7 ^ 1 + 1) / 2) 0 = 2 := by decide
  have ha : aTrace (4 : ZMod 7) = 0 := by decide
  have h2 := h1.1
  rw [hw, ha] at h2
  norm_num at h2

theorem refute_claim_12 : ¬ claim_12 := by
  intro h
  have h1 := h 7 1 (ZMod 7) (by norm_num) (by decide) le_rfl (by simp [ZMod.card]) 3
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hw : cOmega (3 : ZMod 7) ((7 ^ 1 + 1) / 2) 1 = 3 := by decide
  have ha : aTrace (3 : ZMod 7) = 0 := by decide
  have h2 := h1.2.1
  rw [hw, ha] at h2
  norm_num at h2

end Audit.A4062
