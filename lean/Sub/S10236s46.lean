import Mathlib
import Audit.A10236
import Audit.A10236s46

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10236s46

theorem solution : Audit.A10236.claim_46 ↔ Audit.A10236s46.claim_1 := by
  constructor
  · intro h46 p hp hexp n gamma hg0 hg1 hsis0 hsis1
    have hlog : Real.log (Audit.A10236s46.sisSize n gamma : ℝ) < Real.log (n : ℝ) := by
      exact Real.log_lt_log (by exact_mod_cast hsis0) (by exact_mod_cast hsis1)
    exact (And.intro h46 hlog).2
  · intro h1 p d xi hxi hev hgrowth
    obtain ⟨B, hBpos, hp_exp⟩ := hgrowth
    let q : ℕ → ℕ := fun n => max (p n) 1
    have hqpos : ∀ n : ℕ, 0 < q n := by
      intro n
      exact lt_of_lt_of_le Nat.zero_lt_one (le_max_right (p n) 1)
    have hq_growth : Audit.A10236s46.exponentialGrowth q xi := by
      constructor
      · exact hxi
      · refine ⟨B, hBpos, ?_⟩
        filter_upwards [hev, hp_exp] with n hn hle
        have hq_eq : q n = p n := by
          dsimp [q]
          exact max_eq_left hn.1
        rw [hq_eq]
        have hp1 : (1 : ℝ) ≤ (p n : ℝ) := by exact_mod_cast hn.1
        have hppos : 0 < (p n : ℝ) := lt_of_lt_of_le zero_lt_one hp1
        calc
          Real.log (p n : ℝ) ≤ Real.log (Real.exp (B * (n : ℝ) ^ xi)) :=
            Real.log_le_log hppos hle
          _ = B * (n : ℝ) ^ xi := Real.log_exp _
    have hexpq : ∃ xi : ℝ, Audit.A10236s46.exponentialGrowth q xi :=
      ⟨xi, hq_growth⟩
    have hp_abs_bound :
        ∀ᶠ n : ℕ in Filter.atTop,
          |Real.log (p n : ℝ)| ≤ B * (n : ℝ) ^ xi := by
      filter_upwards [hev, hp_exp] with n hn hle
      have hp1 : (1 : ℝ) ≤ (p n : ℝ) := by exact_mod_cast hn.1
      have hppos : 0 < (p n : ℝ) := lt_of_lt_of_le zero_lt_one hp1
      have hlog_nonneg : 0 ≤ Real.log (p n : ℝ) := Real.log_nonneg hp1
      have hlog_le : Real.log (p n : ℝ) ≤ B * (n : ℝ) ^ xi := by
        calc
          Real.log (p n : ℝ) ≤ Real.log (Real.exp (B * (n : ℝ) ^ xi)) :=
            Real.log_le_log hppos hle
          _ = B * (n : ℝ) ^ xi := Real.log_exp _
      rw [abs_of_nonneg hlog_nonneg]
      exact hlog_le
    have hd_log :
        ∀ᶠ n : ℕ in Filter.atTop,
          Real.log (d n : ℝ) < Real.log (n : ℝ) := by
      filter_upwards [hev] with n hn
      have hdpos_nat : 0 < d n :=
        lt_of_lt_of_le Nat.zero_lt_one hn.2.1
      have hnpos_nat : 0 < n := lt_trans hdpos_nat hn.2.2
      have hdpos : (0 : ℝ) < (d n : ℝ) := by exact_mod_cast hdpos_nat
      have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hnpos_nat
      let gamma : ℝ := (d n : ℝ) / (n : ℝ)
      have hgamma_pos : 0 < gamma := by
        dsimp [gamma]
        exact div_pos hdpos hnpos
      have hgamma_lt : gamma < 1 := by
        dsimp [gamma]
        rw [div_lt_one hnpos]
        exact_mod_cast hn.2.2
      have hsis_eq : Audit.A10236s46.sisSize n gamma = d n := by
        dsimp [Audit.A10236s46.sisSize, gamma]
        have hnne : (n : ℝ) ≠ 0 := ne_of_gt hnpos
        have hmul : ((d n : ℝ) / (n : ℝ)) * (n : ℝ) = (d n : ℝ) := by
          field_simp [hnne]
        rw [hmul]
        exact Nat.floor_natCast (d n)
      have hsis_pos : 0 < Audit.A10236s46.sisSize n gamma := by
        rw [hsis_eq]
        exact hdpos_nat
      have hsis_lt : Audit.A10236s46.sisSize n gamma < n := by
        rw [hsis_eq]
        exact hn.2.2
      have hres :=
        h1 q hqpos hexpq n gamma hgamma_pos hgamma_lt hsis_pos hsis_lt
      rw [hsis_eq] at hres
      exact hres
    refine ⟨B, hBpos, ?_⟩
    exact hp_abs_bound.and hd_log

end Sub.S10236s46
