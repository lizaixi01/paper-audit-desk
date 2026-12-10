import Mathlib

set_option autoImplicit false

namespace Audit.A1639

/-- Auxiliary set Psi_B from Definition 2.1: positive integers b with totient b at most B. -/
def psiSet (B : ℝ) : Set ℕ := {b | (Nat.totient b : ℝ) ≤ B}

/-- Auxiliary set F_B from Definition 2.1: reduced fractions a/b with b in Psi_B. -/
def fSet (B : ℝ) : Set ℚ :=
  {q | ∃ (b a : ℕ), b ∈ psiSet B ∧ 1 ≤ a ∧ a ≤ b ∧ Nat.Coprime a b ∧
    q = (a : ℚ) / (b : ℚ)}

/-- Theorem 1.1: lower bound for the number of irrational odd zeta values. -/
def claim_1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ s : ℕ, N ≤ s → Odd s →
    ((Real.sqrt
        (4 * (∑' m : ℕ, (((m : ℝ) + 1) ^ 2)⁻¹) *
          (∑' m : ℕ, (((m : ℝ) + 1) ^ 3)⁻¹) /
          (∑' m : ℕ, (((m : ℝ) + 1) ^ 6)⁻¹) *
          (1 - Real.log ((Real.sqrt (4 * (Real.exp 1) ^ 2 + 1) - 1) / 2))) - ε) *
      Real.sqrt (s : ℝ) / Real.sqrt (Real.log (s : ℝ))) ≤
    (Nat.card {i : ℕ | 3 ≤ i ∧ i ≤ s ∧ Odd i ∧
      Irrational (∑' m : ℕ, (((m : ℝ) + 1) ^ i)⁻¹)} : ℝ)

/-- Proposition 2.2(1): asymptotic card of Psi_B. -/
def claim_2 : Prop :=
  Filter.Tendsto (fun B : ℝ => (Nat.card (psiSet B) : ℝ) / B) Filter.atTop
    (nhds
      ((∑' m : ℕ, (((m : ℝ) + 1) ^ 2)⁻¹) *
        (∑' m : ℕ, (((m : ℝ) + 1) ^ 3)⁻¹) /
        (∑' m : ℕ, (((m : ℝ) + 1) ^ 6)⁻¹)))

/-- Proposition 2.2(2): the fractions k/b lie in F_B. -/
def claim_3 : Prop :=
  ∀ (B : ℝ) (b : ℕ), b ∈ psiSet B → ∀ k : ℕ, 1 ≤ k → k ≤ b →
    (k : ℚ) / (b : ℚ) ∈ fSet B

/-- Proposition 2.2(3): card of F_B is at most B squared for large B. -/
def claim_4 : Prop :=
  ∃ B₀ : ℝ, ∀ B : ℝ, B₀ ≤ B → (Nat.card (fSet B) : ℝ) ≤ B ^ 2

/-- Proposition 4.2(1): unique positive root and sign pattern of f. -/
def claim_5 : Prop :=
  ∀ (r : ℚ) (s m : ℕ), 0 < r → 1 ≤ m →
    0 < ((s : ℝ) + 1) - (2 * (r : ℝ) + 1) * (m : ℝ) →
    ∃! x₀ : ℝ, 0 < x₀ ∧
      (((x₀ + (2 * (r : ℝ) + 1)) / x₀) ^ m *
        ((x₀ + (r : ℝ)) / (x₀ + (r : ℝ) + 1)) ^ (s + 1) = 1) ∧
      (∀ x : ℝ, 0 < x → x < x₀ → 1 <
        (((x + (2 * (r : ℝ) + 1)) / x) ^ m *
          ((x + (r : ℝ)) / (x + (r : ℝ) + 1)) ^ (s + 1))) ∧
      (∀ x : ℝ, x₀ < x →
        (((x + (2 * (r : ℝ) + 1)) / x) ^ m *
          ((x + (r : ℝ)) / (x + (r : ℝ) + 1)) ^ (s + 1)) < 1) ∧
      x₀ < ((r : ℝ) * ((r : ℝ) + 1) * (m : ℝ)) /
        (((s : ℝ) + 1) - (2 * (r : ℝ) + 1) * (m : ℝ))

/-- Proposition 6.1 in epsilon form: lower bound for products of prime powers. -/
def claim_6 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ D₀ : ℕ, ∀ (D : ℕ) (b : Fin D → ℕ),
    D₀ ≤ D → Function.Injective b → (∀ i, 1 ≤ b i) →
    Real.exp
        (((1 / 2 : ℝ) *
            ((∑' m : ℕ, (((m : ℝ) + 1) ^ 6)⁻¹) /
              ((∑' m : ℕ, (((m : ℝ) + 1) ^ 2)⁻¹) *
                (∑' m : ℕ, (((m : ℝ) + 1) ^ 3)⁻¹))) - ε) *
          ((D : ℝ) ^ 2 * Real.log (D : ℝ))) ≤
      ∏ i : Fin D, (b i : ℝ) ^ (Nat.totient (b i))

end Audit.A1639
