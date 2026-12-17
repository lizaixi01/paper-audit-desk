import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A6170

open Filter

/-- Lemma 2.1, final count of disjoint bare paths. -/
def claim_1 : Prop :=
  ∀ (k l n : ℕ), 0 < k → 0 < l → 0 < n →
  ∀ (T : SimpleGraph (Fin n)) [DecidableRel T.Adj], T.IsTree →
    {v | T.degree v = 1}.ncard ≤ l →
  ∀ (m : ℕ) (v : Fin m → Fin (k + 1) → Fin n),
    (∀ j, Function.Injective (v j) ∧
      (∀ i : Fin k, T.Adj (v j i.castSucc) (v j i.succ)) ∧
      ∀ i, T.degree (v j i) = 2) →
    (∀ j t, j ≠ t → Disjoint (Set.range (v j)) (Set.range (v t))) →
    (((Set.range (Function.uncurry v))ᶜ.ncard : ℝ) < (2 * (l : ℝ) - 2) * ((k : ℝ) + 1)) →
    ((n : ℝ) - (2 * (l : ℝ) - 2) * ((k : ℝ) + 1)) / ((k : ℝ) + 1) ≤ (m : ℝ)

theorem prove_claim_1 : claim_1 := by
  intro k l n _ _ _ T _ _ _ m v hv hd hc
  have hi : Function.Injective (Function.uncurry v) := by
    rintro ⟨j,i⟩ ⟨t,s⟩ h
    change v j i = v t s at h
    by_cases e : j = t
    · subst t
      exact Prod.ext rfl ((hv j).1 h)
    · exact (Set.disjoint_left.mp (hd j t e) ⟨i, rfl⟩ ⟨s, h.symm⟩).elim
  have hmn := Fintype.card_le_of_injective _ hi
  simp only [Fintype.card_prod, Fintype.card_fin] at hmn
  rw [Set.ncard_compl, Set.ncard_range_of_injective hi] at hc
  simp only [Nat.card_eq_fintype_card, Fintype.card_fin, Fintype.card_prod,
    Nat.cast_sub hmn, Nat.cast_mul, Nat.cast_add, Nat.cast_one] at hc
  rw [div_le_iff₀ (by positivity : 0 < (k : ℝ) + 1)]
  linarith

/-- Lemma 2.2, the strict exponential comparison and its decay relative to 1/n. -/
def claim_2 : Prop :=
  ∀ (a : ℝ), 0 < a → a < 1 → ∀ (p Δ : ℕ → ℝ),
    (∀ᶠ n in atTop, 0 ≤ Δ n ∧ 0 ≤ p n ∧ p n ≤ 1 ∧
      3 * Δ n + 5 * Real.log n ≤ a * n * p n) →
    (∀ n : ℕ, 2 ≤ n → 0 ≤ Δ n → 3 * Δ n + 5 * Real.log n ≤ a * n * p n →
      Real.exp (-((a * n * p n - Δ n) ^ 2) / (2 * (a * n * p n))) <
        Real.exp (-2 * (a * n * p n) / 9)) ∧
    Tendsto (fun n : ℕ => Real.exp (-2 * (a * n * p n) / 9) / (1 / (n : ℝ))) atTop (nhds 0)

theorem prove_claim_2 : claim_2 := by
  intro a _ _ p Δ h
  constructor
  · intro n hn hd hb
    have hl := Real.log_pos (show (1 : ℝ) < n by exact_mod_cast (show 1 < n by omega))
    set μ := a * n * p n
    have hμ : 0 < μ := by linarith
    have hsq : 0 < (μ - 3 * Δ n) * (5 * μ - 3 * Δ n) :=
      mul_pos (by linarith) (by linarith)
    rw [Real.exp_lt_exp, div_lt_iff₀ (by positivity : 0 < 2 * μ)]
    linarith only [hsq]
  · have hl : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    have hu : Tendsto (fun n : ℕ => Real.exp ((-1 / 9) * Real.log n)) atTop (nhds 0) :=
      Real.tendsto_exp_atBot.comp (hl.const_mul_atTop_of_neg (by norm_num : (-1 / 9 : ℝ) < 0))
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    · filter_upwards with n
      positivity
    · filter_upwards [h, eventually_gt_atTop 0] with n hn hn0
      have hpos : (0 : ℝ) < n := by exact_mod_cast hn0
      rw [div_div_eq_mul_div, div_one]
      calc
        _ = Real.exp (-2 * (a * n * p n) / 9 + Real.log n) := by
          rw [Real.exp_add, Real.exp_log hpos]
        _ ≤ _ := Real.exp_le_exp.mpr (by linarith [hn.1, hn.2.2.2])

/-- Theorem 1, Case 1, probability threshold for Lemma 2.3. -/
def claim_3 : Prop :=
  ∀ (ε δ Δ p : ℝ) (n : ℕ), 0 < ε → ε < 1 → δ = ε / 10 → 0 < n → 0 < Δ →
    40 * Δ * Real.log (n : ℝ) / (ε * n) ≤ p →
    2 * Δ * Real.log (δ * n) / (δ * n) ≤ p / 2

theorem prove_claim_3 : claim_3 := by
  intro ε δ Δ p n he he1 hd hn hΔ hp
  subst δ
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hlog := Real.log_le_log (by positivity : 0 < ε / 10 * (n : ℝ))
    (mul_le_of_le_one_left hn0.le (by linarith))
  calc
    _ ≤ 2 * Δ * Real.log n / (ε / 10 * n) := by gcongr
    _ = 40 * Δ * Real.log n / (ε * n) / 2 := by field_simp; ring
    _ ≤ p / 2 := by gcongr

end Audit.A6170
