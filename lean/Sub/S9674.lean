import Mathlib
import Audit.A9204

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9674

lemma aux639_div_lt {c x y : ℚ} (hc : 0 < c) (hx : 0 < x) (hxy : x < y) :
    c / (y + 1) < c / (x + 1) :=
  div_lt_div_of_pos_left hc (by linarith) (by linarith)

lemma aux639_pow_lt {q : ℕ} (hq : 2 ≤ q) {a a' : ℕ} (h : a < a') :
    (q : ℚ) ^ a < (q : ℚ) ^ a' := by
  apply pow_lt_pow_right₀ _ h
  exact_mod_cast (by omega : 1 < q)

theorem prove_claim_1 : Audit.A9204.claim_1 := by
  intro Q hQ
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a a' b c e _ haa
    have hterm : (5 : ℚ) / ((2 : ℚ) ^ (a' + 2) + 1) <
        5 / ((2 : ℚ) ^ (a + 2) + 1) :=
      aux639_div_lt (by norm_num) (by positivity)
        (aux639_pow_lt (by norm_num) (by omega))
    unfold Audit.A9204.x2605_20976_compValue
    linarith
  · intro a b b' c e _ hbb
    have hterm : (10 : ℚ) / ((3 : ℚ) ^ (b' + 1) + 1) <
        10 / ((3 : ℚ) ^ (b + 1) + 1) :=
      aux639_div_lt (by norm_num) (by positivity)
        (aux639_pow_lt (by norm_num) (by omega))
    unfold Audit.A9204.x2605_20976_compValue
    linarith
  · intro a b c c' e _ hcc
    have hterm : (6 : ℚ) / ((5 : ℚ) ^ (c' + 1) + 1) <
        6 / ((5 : ℚ) ^ (c + 1) + 1) :=
      aux639_div_lt (by norm_num) (by positivity)
        (aux639_pow_lt (by norm_num) (by omega))
    unfold Audit.A9204.x2605_20976_compValue
    linarith
  · intro a b c e e' he q hqQ hqe hother
    have hq2 : 2 ≤ q := (hQ q hqQ).1.two_le
    have hsum : (∑ r ∈ Q, 1 / ((r : ℚ) ^ (e' r) + 1)) <
        ∑ r ∈ Q, 1 / ((r : ℚ) ^ (e r) + 1) := by
      apply Finset.sum_lt_sum
      · intro r hr
        by_cases hrq : r = q
        · subst hrq
          exact le_of_lt (aux639_div_lt one_pos (by positivity)
            (aux639_pow_lt hq2 hqe))
        · rw [hother r hr hrq]
      · refine ⟨q, hqQ, ?_⟩
        exact aux639_div_lt one_pos (by positivity) (aux639_pow_lt hq2 hqe)
    unfold Audit.A9204.x2605_20976_compValue
    linarith

end Sub.S9674
