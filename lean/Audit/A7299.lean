import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A7299

open Filter

def fc (c : ℂ) : ℂ → ℂ := fun z => z ^ 2 + c

def fcHat (c : ℂ) : Option ℂ → Option ℂ := Option.map (fc c)

def preper (c : ℂ) : Set (Option ℂ) :=
  {x | ∃ n m : ℕ, n < m ∧ (fcHat c)^[n] x = (fcHat c)^[m] x}

noncomputable def esc (c z : ℂ) : ℝ :=
  limUnder atTop (fun n : ℕ => (1 / 2 ^ n : ℝ) * Real.log (max ‖(fc c)^[n] z‖ 1))

def filledJulia (c : ℂ) : Set ℂ :=
  {z | ∃ B : ℝ, ∀ n : ℕ, ‖(fc c)^[n] z‖ ≤ B}

noncomputable def juliaSet (c : ℂ) : Set ℂ := frontier (filledJulia c)

def claim_1 : Prop :=
  ∃ B : ℕ, ∀ c1 c2 : ℂ, c1 ≠ c2 → (preper c1 ∩ preper c2).encard ≤ (B : ℕ∞)

def claim_2 : Prop :=
  ∀ c : ℂ, 2 < ‖c‖ →
    Real.log ‖c‖ - Real.log 2 ≤ esc c c ∧ esc c c ≤ Real.log ‖c‖ + Real.log 2

def claim_3 : Prop :=
  ∀ c z : ℂ, 2 < ‖c‖ → 2 * Real.exp (esc c 0) < ‖z‖ →
    Real.log ‖z‖ - Real.log 2 ≤ esc c z ∧ esc c z ≤ Real.log ‖z‖ + Real.log 2

def claim_4 : Prop :=
  ∀ c : ℂ, 25 ≤ ‖c‖ → ∀ n : ℕ, 1 ≤ n → ∀ z : ℂ,
    Metric.infDist z (juliaSet c) < 1 / (5 * 3 ^ n * ‖c‖ ^ (((n : ℝ) - 2) / 2)) →
      esc c z ≤ (1 / 2 ^ n : ℝ) * (Real.log ‖c‖ + Real.log 2) ∧
        (1 / 2 ^ n : ℝ) * (Real.log ‖c‖ + Real.log 2) < (1 / 2 ^ (n - 1) : ℝ) * Real.log ‖c‖

def claim_5 : Prop :=
  ∀ L : ℝ, 27 ≤ L → ∀ r : ℝ, 0 < r → r < 1 / 4 → ∀ c z : ℂ,
    Metric.infDist z (filledJulia c) < 1 / (max ‖c‖ L) ^ (3 * Real.log (1 / r)) →
      esc c z ≤ r * Real.log (max ‖c‖ L)

end Audit.A7299
