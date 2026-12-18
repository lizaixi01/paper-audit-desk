import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A7064

open SimpleGraph
open scoped Classical

/-- Lemma 4.3 (as printed): a bipartite graph with parts of size m and n and at least
alpha * m * n edges contains a complete bipartite subgraph K_2(s,t) with s = floor (c log n)
and t > n ^ (1 - c * log alpha / 2). -/
def claim_1 : Prop :=
  ∀ (α c : ℝ) (n m : ℕ),
    0 < α → α ≤ 1 →
    1 ≤ c * Real.log (n : ℝ) →
    c * Real.log (n : ℝ) ≤ α * (m : ℝ) / 2 + 1 →
    ∀ (G : SimpleGraph (Fin m ⊕ Fin n)),
      (∀ u v, G.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)) →
      (G.edgeFinset.card : ℝ) ≥ α * (m : ℝ) * (n : ℝ) →
      ∃ (S : Finset (Fin m)) (T : Finset (Fin n)),
        (∀ a ∈ S, ∀ b ∈ T, G.Adj (Sum.inl a) (Sum.inr b)) ∧
        S.card = Nat.floor (c * Real.log (n : ℝ)) ∧
        (T.card : ℝ) > (n : ℝ) ^ (1 - c * Real.log α / 2)
/-! Refutation of the printed Lemma 4.3: the exponent 1 - c log alpha / 2 is at
least 1, while T is a subset of the part of size n. Counterexample K_{2,3} with
alpha = 1/2, c = 1, n = 3, m = 2. -/

def bip23 : SimpleGraph (Fin 2 ⊕ Fin 3) where
  Adj u v := (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)
  symm := ⟨by intro u v h; tauto⟩
  loopless := ⟨by intro u h; rcases u with a | b <;> simp at h⟩

theorem refute_claim_1 : ¬ claim_1 := by
  intro h
  have hlog3_ge : 1 ≤ Real.log (3 : ℝ) := by
    rw [Real.le_log_iff_exp_le (by norm_num : (0 : ℝ) < 3)]
    have := Real.exp_one_lt_d9
    linarith
  have hlog3_le : Real.log (3 : ℝ) ≤ (1 / 2 : ℝ) * (2 : ℝ) / 2 + 1 := by
    rw [Real.log_le_iff_le_exp (by norm_num : (0 : ℝ) < 3)]
    have he := Real.exp_one_gt_d9
    have hexp3 : (3 : ℝ) ^ 2 ≤ (Real.exp (3 / 2 : ℝ)) ^ 2 := by
      have hsq : (Real.exp (3 / 2 : ℝ)) ^ 2 = (Real.exp 1) ^ 3 := by
        rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
        congr 1; norm_num
      rw [hsq]
      have : (2.7 : ℝ) ^ 3 < (Real.exp 1) ^ 3 := by
        exact pow_lt_pow_left₀ (by linarith) (by norm_num) (by norm_num)
      linarith [show (2.7 : ℝ) ^ 3 = 19.683 by norm_num]
    have hpos : 0 ≤ Real.exp (3 / 2 : ℝ) := (Real.exp_pos _).le
    have hle : (3 : ℝ) ≤ Real.exp (3 / 2 : ℝ) := by nlinarith
    have h32 : (1 / 2 : ℝ) * (2 : ℝ) / 2 + 1 = 3 / 2 := by norm_num
    rw [h32]
    exact hle
  have hcard : (bip23.edgeFinset.card : ℝ) ≥ (1 / 2 : ℝ) * (2 : ℝ) * (3 : ℝ) := by
    have h2 : (2 * bip23.edgeFinset.card : ℝ) =
        ∑ u : Fin 2 ⊕ Fin 3, (bip23.degree u : ℝ) := by
      exact_mod_cast (SimpleGraph.sum_degrees_eq_twice_card_edges bip23).symm
    have hsum : ∑ u : Fin 2 ⊕ Fin 3, (bip23.degree u : ℝ) = 12 := by
      simp_rw [SimpleGraph.degree_eq_sum_if_adj]
      simp [Fintype.sum_sum_type, bip23]
      norm_num
    linarith
  have hmain := h (1 / 2) 1 3 2 (by norm_num) (by norm_num)
    (by simpa using hlog3_ge) (by simpa using hlog3_le)
    bip23 (fun _ _ hadj => hadj) hcard
  obtain ⟨S, T, _, _, hT⟩ := hmain
  have hTle : (T.card : ℝ) ≤ 3 := by
    have : T.card ≤ 3 := by simpa [Fintype.card_fin] using Finset.card_le_univ T
    exact_mod_cast this
  have hlog_neg : Real.log (1 / 2 : ℝ) < 0 := by
    exact Real.log_neg (by norm_num) (by norm_num)
  have hexp_gt : (1 : ℝ) < 1 - 1 * Real.log (1 / 2 : ℝ) / 2 := by linarith
  have hpow_gt : (3 : ℝ) < (3 : ℝ) ^ (1 - 1 * Real.log (1 / 2 : ℝ) / 2) := by
    calc (3 : ℝ) = (3 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 3).symm
      _ < (3 : ℝ) ^ (1 - 1 * Real.log (1 / 2 : ℝ) / 2) :=
        Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hexp_gt
  linarith

end Audit.A7064
