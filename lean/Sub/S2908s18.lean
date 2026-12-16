import Mathlib
import Audit.A2908
import Audit.A2908s18

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2908s18

lemma l_nk_eq_ofReal (a b : ℝ) (n k : ℕ) :
    Audit.A2908.L_nk n k (a : ℂ) (b : ℂ) = (Audit.A2908s18.Lnum a b n k : ℂ) := by
  rw [Audit.A2908.L_nk_eq_sum]
  unfold Audit.A2908s18.Lnum
  push_cast
  rfl

lemma y1_eq_ofReal (n k : ℕ) :
    Audit.A2908.y1 n k 1 = (Audit.A2908s18.yOne n k : ℂ) := by
  rw [Audit.A2908.y1_eq_sum]
  unfold Audit.A2908s18.yOne
  push_cast
  simp only [one_div, one_pow]

lemma eq_pointwise (a b c : ℝ) (n k : ℕ) :
    (Audit.A2908.L_nk n k (a : ℂ) (b : ℂ) =
      (k.factorial : ℂ) *
        ∑ j ∈ Finset.range (n + 1),
          (Nat.choose n j : ℂ) * (2 * (c : ℂ)) ^ (n - j) * Audit.A2908.y1 (n - j) k 1 *
            ((Audit.A2908.fib_int (j : ℤ) a b : ℂ) * ((a : ℂ) - 2 * (c : ℂ) * (k : ℂ) ^ j) +
              (Audit.A2908.fib_int ((j : ℤ) - 1) a b : ℂ)))
    ↔
    (Audit.A2908s18.Lnum a b n k =
      (Nat.factorial k : ℝ) *
        ∑ j ∈ Finset.range (n + 1),
          (Nat.choose n j : ℝ) *
            (2 * c) ^ (n - j) *
            Audit.A2908s18.yOne (n - j) k *
            (Audit.A2908s18.fnum a b (j : ℤ) * (a - 2 * c * (k : ℝ) ^ j) +
              Audit.A2908s18.fnum a b ((j : ℤ) - 1))) := by
  rw [l_nk_eq_ofReal]
  have hrhs :
      (k.factorial : ℂ) *
        ∑ j ∈ Finset.range (n + 1),
          (Nat.choose n j : ℂ) * (2 * (c : ℂ)) ^ (n - j) * Audit.A2908.y1 (n - j) k 1 *
            ((Audit.A2908.fib_int (j : ℤ) a b : ℂ) * ((a : ℂ) - 2 * (c : ℂ) * (k : ℂ) ^ j) +
              (Audit.A2908.fib_int ((j : ℤ) - 1) a b : ℂ)) =
      (((Nat.factorial k : ℝ) *
        ∑ j ∈ Finset.range (n + 1),
          (Nat.choose n j : ℝ) *
            (2 * c) ^ (n - j) *
            Audit.A2908s18.yOne (n - j) k *
            (Audit.A2908s18.fnum a b (j : ℤ) * (a - 2 * c * (k : ℝ) ^ j) +
              Audit.A2908s18.fnum a b ((j : ℤ) - 1))) : ℂ) := by
    have hfib : ∀ m : ℤ, Audit.A2908.fib_int m a b = Audit.A2908s18.fnum a b m := fun _ => rfl
    simp_rw [y1_eq_ofReal, hfib]
    push_cast
    rfl
  rw [hrhs, ← Complex.ofReal_mul, Complex.ofReal_inj]

theorem solution : Audit.A2908.claim_18 ↔ Audit.A2908s18.claim_1 := by
  constructor
  · intro h a b c n k h1 h2 h3 h4
    exact (eq_pointwise a b c n k).mp (h a b c h1 h2 h3 h4 n k)
  · intro h a b c h1 h2 h3 h4 n k
    exact (eq_pointwise a b c n k).mpr (h a b c n k h1 h2 h3 h4)

end Sub.S2908s18
