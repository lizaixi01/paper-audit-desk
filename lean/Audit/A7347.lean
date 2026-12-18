import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A7347

open scoped Interval

noncomputable def expo (t : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * t)

noncomputable def sumS (k : ℕ) (α x y : ℝ) : ℂ :=
  ∑ n ∈ Finset.Ioc ⌊x - y⌋₊ ⌊x⌋₊, (ArithmeticFunction.vonMangoldt n : ℂ) * expo (α * (n : ℝ) ^ k)

noncomputable def congSum (k : ℕ) (a q : ℕ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 q, expo (((a : ℝ) * (n : ℝ) ^ k) / (q : ℝ))

noncomputable def integralTerm (k : ℕ) (lam x y : ℝ) : ℂ :=
  ∫ u in (x - y)..x, expo (lam * u ^ k)

noncomputable def Lparam (x : ℝ) (q : ℕ) : ℝ := Real.log (x * q)

noncomputable def tauParam (k : ℕ) (b1 : ℝ) (x y : ℝ) (q : ℕ) : ℝ :=
  y ^ (2 * k - 1) / x ^ (k - 1) * (Lparam x q) ^ (-b1)

noncomputable def etaK (k : ℕ) : ℝ :=
  2 / (4 * (k : ℝ) - 5 + 2 * Real.sqrt ((2 * (k : ℝ) - 2) * (2 * (k : ℝ) - 3)))

noncomputable def cK (A b1 : ℝ) (k : ℕ) : ℝ :=
  (2 * A + 22 + (2 * Real.sqrt (2 * (k : ℝ) - 3) / Real.sqrt (2 * (k : ℝ) - 2) - 1) * b1) /
    (2 * Real.sqrt ((2 * (k : ℝ) - 2) * (2 * (k : ℝ) - 3)) - (2 * (k : ℝ) - 3))

def claim_1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∀ A b b1 : ℝ, 0 < A → 0 < b → 0 < b1 →
    ∃ x0 C : ℝ, 1 < x0 ∧ 0 ≤ C ∧
      ∀ x : ℝ, x0 ≤ x → ∀ y : ℝ, ∀ a q : ℕ, 1 ≤ q → Nat.Coprime a q →
        (q : ℝ) ≤ (Lparam x q) ^ b →
        ∀ lam : ℝ, |lam| ≤ 1 / ((q : ℝ) * tauParam k b1 x y q) →
          (lam ≤ 1 / (2 * Real.pi * (k : ℝ) ^ 2 * x ^ (k - 2) * y ^ 2) →
            y ≥ x ^ ((5 : ℝ) / 8) * (Lparam x q) ^ ((3 / 2) * A + (1 / 4) * b + 18) →
            ‖sumS k ((a : ℝ) / (q : ℝ) + lam) x y -
              ((Nat.totient q : ℂ)⁻¹) * congSum k a q * integralTerm k lam x y‖ ≤
              C * y * (Lparam x q) ^ (-A)) ∧
          (1 / (2 * Real.pi * (k : ℝ) ^ 2 * x ^ (k - 2) * y ^ 2) < lam →
            y ≥ x ^ (1 - 1 / (2 * (k : ℝ) - 1 + etaK k)) * (Lparam x q) ^ (cK A b1 k) →
            ‖sumS k ((a : ℝ) / (q : ℝ) + lam) x y‖ ≤ C * y * (Lparam x q) ^ (-A))

def claim_2 : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧
    ∀ (f g : ℝ → ℝ) (a b m1 M : ℝ), a ≤ b →
      (MonotoneOn (deriv f) (Set.Icc a b) ∨ AntitoneOn (deriv f) (Set.Icc a b)) →
      (MonotoneOn g (Set.Icc a b) ∨ AntitoneOn g (Set.Icc a b)) →
      0 < m1 →
      (∀ u ∈ Set.Icc a b, m1 ≤ |deriv f u|) →
      (∀ u ∈ Set.Icc a b, |g u| ≤ M) →
      ‖∫ u in a..b, (g u : ℂ) * expo (f u)‖ ≤ C * M / m1

def claim_3 : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧
    ∀ (f g : ℝ → ℝ) (a b m2 M : ℝ), a ≤ b →
      (MonotoneOn (deriv (deriv f)) (Set.Icc a b) ∨ AntitoneOn (deriv (deriv f)) (Set.Icc a b)) →
      (MonotoneOn g (Set.Icc a b) ∨ AntitoneOn g (Set.Icc a b)) →
      0 < m2 →
      (∀ u ∈ Set.Icc a b, m2 ≤ |deriv (deriv f) u|) →
      (∀ u ∈ Set.Icc a b, |g u| ≤ M) →
      ‖∫ u in a..b, (g u : ℂ) * expo (f u)‖ ≤ C * M / Real.sqrt m2

noncomputable def deltaRegion (c : ℝ) (q : ℕ) (t : ℝ) : ℝ :=
  c / max (Real.log q)
    ((Real.log (|t| + 3)) ^ ((3 : ℝ) / 4) * (Real.log (Real.log (|t| + 3))) ^ ((3 : ℝ) / 4))

def claim_4 : Prop :=
  ∃ c : ℝ, 0 < c ∧
    ∀ (q : ℕ) [NeZero q] (t σ : ℝ), 1 - deltaRegion c q t ≤ σ →
      ∀ χ : DirichletCharacter ℂ q,
        DirichletCharacter.LFunction χ (σ + t * Complex.I) = 0 →
        ∃ (χ1 : DirichletCharacter ℂ q) (β1 : ℝ),
          (∀ n : ZMod q, (χ1 n).im = 0) ∧
          DirichletCharacter.LFunction χ1 (β1 : ℂ) = 0 ∧
          deriv (DirichletCharacter.LFunction χ1) (β1 : ℂ) ≠ 0 ∧
          σ + t * Complex.I = (β1 : ℂ) ∧
          ∀ (χ2 : DirichletCharacter ℂ q) (β2 : ℝ),
            (∀ n : ZMod q, (χ2 n).im = 0) →
            DirichletCharacter.LFunction χ2 (β2 : ℂ) = 0 →
            1 - deltaRegion c q 0 ≤ β2 →
            χ2 = χ1 ∧ β2 = β1

def claim_5 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧
    ∀ (q : ℕ) [NeZero q], ∀ (χ : DirichletCharacter ℂ q) (β : ℝ),
      (∀ n : ZMod q, (χ n).im = 0) →
      DirichletCharacter.LFunction χ (β : ℂ) = 0 →
      β ≤ 1 - c / (q : ℝ) ^ ε

noncomputable def tauSum (q : ℕ) (χ : DirichletCharacter ℂ q) (a k : ℕ) : ℂ :=
  ∑ h ∈ Finset.Icc 1 q, χ (h : ZMod q) * expo (((a * h ^ k : ℕ) : ℝ) / (q : ℝ))

def claim_6 : Prop :=
  ∀ (a k q : ℕ), 1 ≤ q → 1 ≤ k → Nat.Coprime a q →
    ∀ χ : DirichletCharacter ℂ q,
      ‖tauSum q χ a k‖ ≤ 2 * ((Nat.divisors q).card : ℝ) ^ (Real.log k / Real.log 2) * Real.sqrt q

end Audit.A7347
