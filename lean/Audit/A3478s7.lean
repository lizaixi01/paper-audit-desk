import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3478s7

noncomputable def completelyMultiplicativeNN (g : ℕ → ℂ) : Prop :=
  ∀ m n : ℕ, m ≠ 0 → n ≠ 0 → g (m * n) = g m * g n

noncomputable def liesOnUnitCircleNN (g : ℕ → ℂ) : Prop :=
  ∀ n : ℕ, n ≠ 0 → ‖g n‖ = 1

noncomputable def isDirichletCharacterNN (q : ℕ) (χ : ℕ → ℂ) : Prop :=
  1 ≤ q ∧ (∀ n : ℕ, χ (n + q) = χ n) ∧ χ 1 = 1 ∧
    (∀ m n : ℕ, m ≠ 0 → n ≠ 0 → χ (m * n) = χ m * χ n) ∧
    (∀ n : ℕ, 0 < n → Nat.gcd n q ≠ 1 → χ n = 0)

noncomputable def logarithmicInterval (x w : ℝ) : Finset ℕ :=
  Finset.filter (fun k : ℕ => x / w < (k : ℝ) ∧ (k : ℝ) ≤ x) (Finset.range (⌊x⌋₊ + 1))

noncomputable def logarithmicExpectation (x w : ℝ) (F : ℕ → ℂ) : ℂ :=
  (∑ k ∈ logarithmicInterval x w, ((k : ℂ))⁻¹ * F k) /
    (∑ k ∈ logarithmicInterval x w, ((k : ℂ))⁻¹)

noncomputable def primeSetPH (ε : ℝ) (H : ℕ) : Finset ℕ :=
  Finset.filter (fun p : ℕ => Nat.Prime p ∧ ε ^ 2 / 2 * (H : ℝ) ≤ (p : ℝ) ∧
    (p : ℝ) ≤ ε ^ 2 * (H : ℝ)) (Finset.range (⌊ε ^ 2 * (H : ℝ)⌋₊ + 1))

noncomputable def pretentiousCondition (g₁ : ℕ → ℂ) (A x : ℝ) : Prop :=
  ∀ (q : ℕ) (χ : ℕ → ℂ) (t : ℝ), isDirichletCharacterNN q χ → (q : ℝ) ≤ A →
    |t| ≤ A * x →
    A ≤ ∑ p ∈ Finset.filter (fun p : ℕ => Nat.Prime p ∧ (p : ℝ) ≤ x)
      (Finset.range (⌊x⌋₊ + 1)),
      (1 - (g₁ p * starRingEnd ℂ (χ p) * (p : ℂ) ^ (-(t : ℂ) * Complex.I)).re) / (p : ℝ)

noncomputable def claim_1 : Prop :=
  ∃ c₁ : ℝ, 0 < c₁ ∧ ∃ c₂ : ℝ, 0 < c₂ ∧
  ∀ (a : ℕ) (b h : ℤ), 1 ≤ a → h ≠ 0 →
  ∃ δ : ℝ, 0 < δ ∧
  ∀ ε : ℝ, 0 < ε → ε < δ →
  ∃ tHminus : ℕ, 3 ≤ tHminus ∧ ∀ Hminus : ℕ, tHminus ≤ Hminus →
  ∃ tHplus : ℕ, ∀ Hplus : ℕ, tHplus ≤ Hplus →
  ∃ tA : ℝ, 0 < tA ∧ ∀ A : ℝ, tA ≤ A →
  ∀ (x w : ℝ) (g₁ g₂ : ℕ → ℂ) (H : ℕ),
    completelyMultiplicativeNN g₁ → completelyMultiplicativeNN g₂ →
    liesOnUnitCircleNN g₁ → liesOnUnitCircleNN g₂ →
    pretentiousCondition g₁ A x →
    A ≤ w → w ≤ x / Real.log x → x / Real.log x ≤ x →
    Hminus ≤ H → H ≤ Hplus →
    (∑ k ∈ logarithmicInterval x w, ((k : ℂ))⁻¹) ≠ 0 →
    (∀ k ∈ logarithmicInterval x w, 0 < (k : ℤ) + h) →
    c₁ * ε ≤ ‖logarithmicExpectation x w (fun k : ℕ =>
      (if (k : ℤ) ≡ b [ZMOD (a : ℤ)] then (1 : ℂ) else 0) *
        g₁ k * g₂ (((k : ℤ) + h).toNat))‖ →
    c₂ * ε * (H : ℝ) / Real.log (H : ℝ) ≤
      ‖logarithmicExpectation x w (fun k : ℕ =>
        ∑ p ∈ primeSetPH ε H,
        ∑ j ∈ Finset.filter (fun j : ℤ => 1 ≤ j + (p : ℤ) * h ∧ j + (p : ℤ) * h ≤ (H : ℤ))
          (Finset.Icc (1 : ℤ) (H : ℤ)),
          (starRingEnd ℂ (g₁ p) * starRingEnd ℂ (g₂ p)) *
            (if (a : ℤ) * (k : ℤ) + j ≡ (p : ℤ) * b [ZMOD (a : ℤ) * (p : ℤ)] then (1 : ℂ) else 0) *
            g₁ (((a : ℤ) * (k : ℤ) + j).toNat) *
            g₂ (((a : ℤ) * (k : ℤ) + j + (p : ℤ) * h).toNat))‖

end Audit.A3478s7
