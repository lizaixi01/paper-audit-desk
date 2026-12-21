import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A9102

def padTracePolynomial (p e : ℕ) {F : Type} [Field F] (x : F) : F :=
  ∑ i ∈ Finset.range e, x ^ (p ^ i)

def padCyclotomicClass {F : Type} [Field F] (g : F) (d j : ℕ) : Set F :=
  {y | ∃ x : F, x ≠ 0 ∧ g ^ j * x ^ d = y}

def claim_1 : Prop :=
  ∀ (p ell m e : ℕ) (F : Type) [Field F] [Fintype F],
    Nat.Prime p → Odd p → Nat.Prime ell → Odd ell → ell ≠ p → 0 < m →
    orderOf (p : ZMod (2 * ell ^ m)) = Nat.totient (2 * ell ^ m) →
    e = (ell - 1) * ell ^ (m - 1) → Fintype.card F = p ^ e →
    2 * ell ^ m ∣ p ^ e - 1 →
    ∀ g : F, orderOf g = p ^ e - 1 →
    ∀ j : ℕ,
      padTracePolynomial p e ((g ^ ((p ^ e - 1) / (2 * ell ^ m))) ^ j) =
        if 2 * ell ^ m ∣ j then (((ell - 1) * ell ^ (m - 1) : ℕ) : F)
        else if ell ^ m ∣ j ∧ ¬ 2 ∣ j then (-((ell - 1) * ell ^ (m - 1) : ℕ) : F)
        else if 2 * ell ^ (m - 1) ∣ j ∧ ¬ ell ^ m ∣ j then (-(ell ^ (m - 1) : ℕ) : F)
        else if ell ^ (m - 1) ∣ j ∧ ¬ ell ^ m ∣ j ∧ ¬ 2 ∣ j then (ell ^ (m - 1) : F)
        else 0

def claim_2 : Prop :=
  ∀ (q : ℕ) (F : Type) [Field F] [Fintype F],
    q ≠ 3 → Odd q → (∃ p k : ℕ, Nat.Prime p ∧ 0 < k ∧ q = p ^ k) →
    Fintype.card F = q →
    ∀ (g beta : F) (d : ℕ),
      orderOf g = q - 1 → beta ≠ 0 → 0 < d → d ∣ q - 1 →
      (d : ℝ) ≤ Real.sqrt (2 - 4 / Real.sqrt 5) * (q : ℝ) ^ (1 / 4 : ℝ) →
      ∀ j1 j2 : ℕ, j1 ≤ q - 2 → j2 ≤ q - 2 →
        ∃ gamma : F, gamma ≠ 0 ∧ gamma ≠ beta ∧ gamma ≠ -beta ∧
          gamma + beta ∈ padCyclotomicClass g d j1 ∧
          beta - gamma ∈ padCyclotomicClass g d j2

end Audit.A9102
