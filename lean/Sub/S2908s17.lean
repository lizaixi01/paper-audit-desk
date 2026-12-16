import Mathlib
import Audit.A2908
import Audit.A2908s17

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2908s17

private lemma L_nk_eq_ofReal_lucasOrd (a b : ℝ) (n k : ℕ) :
    Audit.A2908.L_nk n k (a : ℂ) (b : ℂ) = ((Audit.A2908s17.lucasOrd a b n k : ℝ) : ℂ) := by
  rw [Audit.A2908.L_nk_eq_sum]
  unfold Audit.A2908s17.lucasOrd
  push_cast
  refine Finset.sum_congr rfl fun p hp => ?_
  have hpk : p ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
  rw [Nat.cast_sub hpk]

private lemma y2_eq_ofReal_y2 (m j : ℕ) :
    Audit.A2908.y2 m j 1 = ((Audit.A2908s17.y2 m j : ℝ) : ℂ) := by
  rw [Audit.A2908.y2_eq_sum m j 1 one_ne_zero]
  unfold Audit.A2908s17.y2
  push_cast
  simp only [one_div, one_zpow, mul_one]

theorem solution : Audit.A2908.claim_17 ↔ Audit.A2908s17.claim_1 := by
  have hrhs : ∀ (c : ℝ) (n k : ℕ),
      (∑ j ∈ Finset.range (k + 1),
        (Nat.choose k j : ℂ) * ((2 * j).factorial : ℂ) * (-2 : ℂ) ^ (k - j) *
          ∑ m ∈ Finset.range (n / 2 + 1),
            (Nat.choose n (2 * m) : ℂ) * (c : ℂ) ^ (2 * m) * Audit.A2908.y2 m j 1 *
              ((k : ℂ) / 2) ^ (n - 2 * m)) =
      ((∑ j ∈ Finset.range (k + 1),
        ((k.choose j : ℝ) * ((Nat.factorial (2 * j) : ℝ)) * (-2 : ℝ) ^ (k - j) *
          ∑ m ∈ Finset.range (n / 2 + 1),
            ((n.choose (2 * m) : ℝ) * c ^ (2 * m) * Audit.A2908s17.y2 m j *
              ((k : ℝ) / 2) ^ (n - 2 * m))) : ℝ) : ℂ) := by
    intro c n k
    push_cast
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [y2_eq_ofReal_y2]
  constructor
  · intro h n k a b c h1 h2 h3 h4
    have hc := h a b c h1 h2 h3 h4 n k
    rw [L_nk_eq_ofReal_lucasOrd, hrhs] at hc
    exact Complex.ofReal_inj.mp hc
  · intro h a b c h1 h2 h3 h4 n k
    rw [L_nk_eq_ofReal_lucasOrd, hrhs]
    exact congrArg Complex.ofReal (h n k a b c h1 h2 h3 h4)

end Sub.S2908s17
