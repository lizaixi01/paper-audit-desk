import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Audit.A1933

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S4122

open Audit.A1933

-- Index n refers to a chain of n+1 hexagons throughout.
private theorem chainRootFormula (a : ℚ) (ha : a - 1 ≠ 0) (n : ℕ) :
    chainRoot a n = 21 * (a^(n+1) - 1) / (a - 1) := by
  induction n with
  | zero =>
    simp only [chainRoot, zero_add, pow_one]
    field_simp
  | succ n ih =>
    rw [chainRoot, ih, pow_succ a (n+1)]
    field_simp
    ring

private theorem spiroRootFormula (a : ℚ) (ha : a - 1 ≠ 0) (n : ℕ) :
    spiroRoot a n = 1 + 20 * (a^(n+1) - 1) / (a - 1) := by
  induction n with
  | zero =>
    simp only [spiroRoot, zero_add, pow_one]
    field_simp
    ring
  | succ n ih =>
    rw [spiroRoot, ih, pow_succ a (n+1)]
    field_simp
    ring

private theorem chain_total_formula (a : ℚ) (ha : a - 1 ≠ 0) (n : ℕ) :
    chainTotal a n = 441 * (a^(n+1) - 1) / (a - 1)^2 +
      (36*a - 477) * ((n : ℚ) + 1) / (a - 1) := by
  induction n with
  | zero =>
    simp only [chainTotal, Nat.cast_zero, zero_add, pow_one]
    field_simp
    ring
  | succ n ih =>
    rw [chainTotal, ih, chainRootFormula a ha n, pow_succ a (n+1), Nat.cast_succ]
    field_simp
    ring

private theorem spiro_total_formula (a : ℚ) (ha : a - 1 ≠ 0) (n : ℕ) :
    spiroTotal a n = 400 * (a^(n+1) - 1) / (a - 1)^2 +
      (35*a - 435) * ((n : ℚ) + 1) / (a - 1) + 1 := by
  induction n with
  | zero =>
    simp only [spiroTotal, Nat.cast_zero, zero_add, pow_one]
    field_simp
    ring
  | succ n ih =>
    rw [spiroTotal, ih, spiroRootFormula a ha n, pow_succ a (n+1), Nat.cast_succ]
    field_simp
    ring

theorem prove_claim_2 : Audit.A1933.claim_2 := by
  intro p q n hp hq _
  have ha : 12 + 4*p + q - 1 ≠ 0 := by linarith
  have h := chain_total_formula _ ha n
  rw [show 36*(12 + 4*p + q) - 477 = 144*p + 36*q - 45 by ring] at h
  exact h

theorem prove_claim_3 : Audit.A1933.claim_3 := by
  intro p q n hp hq _
  have ha : 12 + 4*p + q - 1 ≠ 0 := by linarith
  have h := spiro_total_formula _ ha n
  rw [show 35*(12 + 4*p + q) - 435 = 140*p + 35*q - 15 by ring] at h
  exact h

end Sub.S4122
