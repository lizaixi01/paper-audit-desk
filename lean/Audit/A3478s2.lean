import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3478s2

noncomputable def roundGauss (eps : ℝ) (z : ℂ) : ℤ × ℤ :=
  (⌊z.re / (eps ^ 2) + 1 / 2⌋, ⌊z.im / (eps ^ 2) + 1 / 2⌋)

noncomputable def xVar (g1 g2 : ℕ → ℂ) (a H : ℕ) (eps : ℝ) (n : ℕ) : List (ℤ × ℤ) :=
  (List.range H).flatMap fun j =>
    [roundGauss eps (g1 (a * n + j + 1)), roundGauss eps (g2 (a * n + j + 1))]

noncomputable def outcomeSet (x omega : ℝ) : Finset ℕ :=
  (Finset.range (⌊x⌋₊ + 1)).filter fun n => x / omega < (n : ℝ) ∧ (n : ℝ) ≤ x

noncomputable def logWeight (x omega : ℝ) (n : ℕ) : ℝ :=
  (1 / (n : ℝ)) / ∑ m ∈ outcomeSet x omega, (1 / (m : ℝ))

noncomputable def entropyOf {α : Type} [DecidableEq α] (x omega : ℝ) (f : ℕ → α) : ℝ :=
  -∑ v ∈ (outcomeSet x omega).image f,
    (let p := ∑ n ∈ (outcomeSet x omega).filter (fun n => f n = v), logWeight x omega n
     if p ≤ 0 then 0 else p * Real.log (1 / p))

noncomputable def mutualInfo {α β : Type} [DecidableEq α] [DecidableEq β]
    (x omega : ℝ) (fX : ℕ → α) (fY : ℕ → β) : ℝ :=
  entropyOf x omega fX + entropyOf x omega fY -
    entropyOf x omega (fun n => (fX n, fY n))

noncomputable def primeProduct (eps : ℝ) (H : ℕ) : ℕ :=
  ∏ p ∈ (Finset.range (⌊eps ^ 2 * (H : ℝ)⌋₊ + 1)).filter
      (fun p => Nat.Prime p ∧ (eps ^ 2 / 2) * (H : ℝ) < (p : ℝ) ∧
        (p : ℝ) ≤ eps ^ 2 * (H : ℝ)), p

def claim_1 : Prop :=
  ∀ (eps : ℝ) (a : ℕ) (b h : ℤ) (Hminus Hplus : ℕ)
    (A x omega : ℝ) (g1 g2 : ℕ → ℂ),
    0 < eps ∧
    1 ≤ a ∧
    h ≠ 0 ∧
    (a : ℝ) < (Hminus : ℝ) ∧
    ((Int.natAbs b : ℕ) : ℝ) < (Hminus : ℝ) ∧
    ((Int.natAbs h : ℕ) : ℝ) < (Hminus : ℝ) ∧
    1 / eps < (Hminus : ℝ) ∧
    Real.exp (Real.exp (Real.exp 1)) < (Hminus : ℝ) ∧
    Hminus < Hplus ∧
    (Hplus : ℝ) < A ∧
    A ≤ omega ∧
    omega ≤ x / Real.log x ∧
    omega ≤ x ∧
    1 < x ∧
    (∀ m n : ℕ, 0 < m → 0 < n → g1 (m * n) = g1 m * g1 n) ∧
    (∀ m n : ℕ, 0 < m → 0 < n → g2 (m * n) = g2 m * g2 n) ∧
    (∀ n : ℕ, 0 < n → ‖g1 n‖ = 1) ∧
    (∀ n : ℕ, 0 < n → ‖g2 n‖ = 1) ∧
    (∀ (χ : ℕ → ℂ) (q : ℕ), 0 < q → (q : ℝ) ≤ A →
      (∀ n : ℕ, χ n = χ (n % q)) →
      (∀ m n : ℕ, Nat.Coprime m n → χ (m * n) = χ m * χ n) →
      ∀ t : ℝ, |t| ≤ A * x →
        ∑ p ∈ (Finset.range (⌊x⌋₊ + 1)).filter Nat.Prime,
          (1 - (g1 p * star (χ p) *
            Complex.exp ((-(t * Real.log (p : ℝ))) * Complex.I)).re) / (p : ℝ) ≥ A) →
    ∃ H : ℕ,
      Hminus ≤ H ∧
      H ≤ Hplus ∧
      a ∣ H ∧
      mutualInfo x omega
        (xVar g1 g2 a H eps)
        (fun n => n % primeProduct eps H) ≤
        (H : ℝ) / (Real.log (H : ℝ) * Real.log (Real.log (Real.log (H : ℝ))))

end Audit.A3478s2
