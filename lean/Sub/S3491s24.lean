import Mathlib
import Audit.A3491
import Audit.A3491s24

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3491s24

theorem solution : Audit.A3491.claim_24 ↔ Audit.A3491s24.claim_1 := by
  constructor
  · intro hA
    intro c1 c2 hc1 hc2
    by_cases hle : c1 ≤ c2
    · obtain ⟨c, N0, hc, hN0, hprop⟩ := hA c1 c2 hc1 hle
      obtain ⟨N, hNgt⟩ := exists_nat_gt (max (1 / c2) (max (N0 : ℝ) (2 : ℝ)))
      have hN_c : 1 / c2 < (N : ℝ) :=
        lt_of_le_of_lt (le_max_left (1 / c2) (max (N0 : ℝ) (2 : ℝ))) hNgt
      have hN_N0_real : (N0 : ℝ) < (N : ℝ) :=
        lt_of_le_of_lt
          (le_trans (le_max_left (N0 : ℝ) (2 : ℝ))
            (le_max_right (1 / c2) (max (N0 : ℝ) (2 : ℝ)))) hNgt
      have hN_2_real : (2 : ℝ) < (N : ℝ) :=
        lt_of_le_of_lt
          (le_trans (le_max_right (N0 : ℝ) (2 : ℝ))
            (le_max_right (1 / c2) (max (N0 : ℝ) (2 : ℝ)))) hNgt
      have hNgeN0 : N0 ≤ N := by exact_mod_cast (le_of_lt hN_N0_real)
      have hNge2 : 2 ≤ N := by exact_mod_cast (le_of_lt hN_2_real)
      have hNposR : 0 < (N : ℝ) := by
        exact_mod_cast (show 0 < N by omega)
      have hmulgt1 : (1 : ℝ) < c2 * (N : ℝ) := by
        calc
          (1 : ℝ) = c2 * (1 / c2) := by field_simp [ne_of_gt hc2]
          _ < c2 * (N : ℝ) := mul_lt_mul_of_pos_left hN_c hc2
      have hdenpos : 0 < c2 * (N : ℝ) := lt_trans zero_lt_one hmulgt1
      let α : ℝ := 1 / (c2 * (N : ℝ))
      have hαpos : 0 < α := by
        dsimp [α]
        exact div_pos zero_lt_one hdenpos
      have hαlt : α < 1 := by
        dsimp [α]
        exact (div_lt_one hdenpos).mpr hmulgt1
      have hαN : α * (N : ℝ) = 1 / c2 := by
        dsimp [α]
        field_simp [ne_of_gt hc2, ne_of_gt hNposR]
      have hlow_expr : c1 * α * (N : ℝ) = c1 / c2 := by
        calc
          c1 * α * (N : ℝ) = c1 * (α * (N : ℝ)) := by ring
          _ = c1 * (1 / c2) := by rw [hαN]
          _ = c1 / c2 := by ring
      have hlow' : c1 * α * (N : ℝ) ≤ 1 := by
        rw [hlow_expr]
        exact (div_le_one hc2).mpr hle
      have hup_expr : c2 * α * (N : ℝ) = 1 := by
        calc
          c2 * α * (N : ℝ) = c2 * (α * (N : ℝ)) := by ring
          _ = c2 * (1 / c2) := by rw [hαN]
          _ = 1 := by field_simp [ne_of_gt hc2]
      have hup' : (1 : ℝ) ≤ c2 * α * (N : ℝ) := by rw [hup_expr]
      have hsub_nat : ({1} : Finset ℕ) ⊆ Finset.Icc 1 N := by
        intro x hx
        have hx1 : x = 1 := Finset.mem_singleton.mp hx
        subst x
        exact Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
      obtain ⟨a, d, L, hd, hLexp, hit⟩ :=
        hprop N hNgeN0 α hαpos hαlt ({1} : Finset ℕ) ({1} : Finset ℕ)
          hsub_nat hsub_nat (by simpa using hlow') le_rfl (by simpa using hup')
      have hN_real_gt1 : (1 : ℝ) < (N : ℝ) := by
        exact_mod_cast (show 1 < N by omega)
      have hrec : (1 : ℝ) < 1 / α := by
        exact (lt_div_iff₀ hαpos).mpr (by simpa using hαlt)
      have hsqrtα : 0 < Real.sqrt α := Real.sqrt_pos.mpr hαpos
      have hlogrec : 0 < Real.log (1 / α) := Real.log_pos hrec
      have hlogN : 0 < Real.log (N : ℝ) := Real.log_pos hN_real_gt1
      have hsqrtlog : 0 < Real.sqrt (Real.log (N : ℝ)) :=
        Real.sqrt_pos.mpr hlogN
      have hfrac : 0 < Real.sqrt α / Real.log (1 / α) :=
        div_pos hsqrtα hlogrec
      have hargpos :
          0 < c * (Real.sqrt α / Real.log (1 / α)) *
            Real.sqrt (Real.log (N : ℝ)) :=
        mul_pos (mul_pos hc hfrac) hsqrtlog
      have hexp_gt1 :
          (1 : ℝ) <
            Real.exp
              (c * (Real.sqrt α / Real.log (1 / α)) *
                Real.sqrt (Real.log (N : ℝ))) := by
        have hmono := Real.exp_lt_exp.mpr hargpos
        simpa using hmono
      have hLreal : (1 : ℝ) < (L : ℝ) := lt_of_lt_of_le hexp_gt1 hLexp
      have hLgt1 : 1 < L := by exact_mod_cast hLreal
      have hmem0 := hit 0 (by omega)
      have hmem1 := hit 1 hLgt1
      simp [Finset.image₂] at hmem0 hmem1
      have hcontr : False := by omega
      cases hcontr
    · refine ⟨(1 : ℝ), by norm_num, ?_⟩
      intro N A B α hN hα0 hα1 hAb hBb hlow hcard hup
      have hNposR : 0 < (N : ℝ) := by
        exact_mod_cast (show 0 < N by omega)
      have hαNpos : 0 < α * (N : ℝ) := mul_pos hα0 hNposR
      have hchain : c1 * α * (N : ℝ) ≤ c2 * α * (N : ℝ) :=
        le_trans hlow (le_trans hcard hup)
      have hchain' : c1 * (α * (N : ℝ)) ≤ c2 * (α * (N : ℝ)) := by
        simpa [mul_assoc] using hchain
      have h12 : c1 ≤ c2 := le_of_mul_le_mul_right hchain' hαNpos
      have hcontr : False := hle h12
      cases hcontr
  · intro hB
    intro c1 c2 hc1 hle
    have hc2 : 0 < c2 := lt_of_lt_of_le hc1 hle
    obtain ⟨c, hc, hforall⟩ := hB c1 c2 hc1 hc2
    obtain ⟨N, hNgt⟩ := exists_nat_gt (max (1 / c2) (2 : ℝ))
    have hN_c : 1 / c2 < (N : ℝ) :=
      lt_of_le_of_lt (le_max_left (1 / c2) (2 : ℝ)) hNgt
    have hN_2_real : (2 : ℝ) < (N : ℝ) :=
      lt_of_le_of_lt (le_max_right (1 / c2) (2 : ℝ)) hNgt
    have hNge2 : 2 ≤ N := by exact_mod_cast (le_of_lt hN_2_real)
    have hNposR : 0 < (N : ℝ) := by
      exact_mod_cast (show 0 < N by omega)
    have hmulgt1 : (1 : ℝ) < c2 * (N : ℝ) := by
      calc
        (1 : ℝ) = c2 * (1 / c2) := by field_simp [ne_of_gt hc2]
        _ < c2 * (N : ℝ) := mul_lt_mul_of_pos_left hN_c hc2
    have hdenpos : 0 < c2 * (N : ℝ) := lt_trans zero_lt_one hmulgt1
    let α : ℝ := 1 / (c2 * (N : ℝ))
    have hαpos : 0 < α := by
      dsimp [α]
      exact div_pos zero_lt_one hdenpos
    have hαlt : α < 1 := by
      dsimp [α]
      exact (div_lt_one hdenpos).mpr hmulgt1
    have hαN : α * (N : ℝ) = 1 / c2 := by
      dsimp [α]
      field_simp [ne_of_gt hc2, ne_of_gt hNposR]
    have hlow_expr : c1 * α * (N : ℝ) = c1 / c2 := by
      calc
        c1 * α * (N : ℝ) = c1 * (α * (N : ℝ)) := by ring
        _ = c1 * (1 / c2) := by rw [hαN]
        _ = c1 / c2 := by ring
    have hlow' : c1 * α * (N : ℝ) ≤ 1 := by
      rw [hlow_expr]
      exact (div_le_one hc2).mpr hle
    have hup_expr : c2 * α * (N : ℝ) = 1 := by
      calc
        c2 * α * (N : ℝ) = c2 * (α * (N : ℝ)) := by ring
        _ = c2 * (1 / c2) := by rw [hαN]
        _ = 1 := by field_simp [ne_of_gt hc2]
    have hup' : (1 : ℝ) ≤ c2 * α * (N : ℝ) := by rw [hup_expr]
    have hbound_int : ∀ x ∈ ({1} : Finset ℤ), (1 : ℤ) ≤ x ∧ x ≤ (N : ℤ) := by
      intro x hx
      have hx1 : x = 1 := Finset.mem_singleton.mp hx
      subst x
      refine ⟨by norm_num, ?_⟩
      exact_mod_cast (show 1 ≤ N by omega)
    obtain ⟨l, hlexp, hAP⟩ :=
      hforall N ({1} : Finset ℤ) ({1} : Finset ℤ) α
        (show 1 ≤ N by omega) hαpos hαlt hbound_int hbound_int
        (by simpa using hlow') le_rfl (by simpa using hup')
    have hN_real_gt1 : (1 : ℝ) < (N : ℝ) := by
      exact_mod_cast (show 1 < N by omega)
    have hrec : (1 : ℝ) < 1 / α := by
      exact (lt_div_iff₀ hαpos).mpr (by simpa using hαlt)
    have hsqrtα : 0 < Real.sqrt α := Real.sqrt_pos.mpr hαpos
    have hlogrec : 0 < Real.log (1 / α) := Real.log_pos hrec
    have hlogN : 0 < Real.log (N : ℝ) := Real.log_pos hN_real_gt1
    have hsqrtlog : 0 < Real.sqrt (Real.log (N : ℝ)) :=
      Real.sqrt_pos.mpr hlogN
    have hfrac : 0 < Real.sqrt α / Real.log (1 / α) :=
      div_pos hsqrtα hlogrec
    have hargpos :
        0 < c * (Real.sqrt α / Real.log (1 / α)) *
          Real.sqrt (Real.log (N : ℝ)) :=
      mul_pos (mul_pos hc hfrac) hsqrtlog
    have hexp_gt1 :
        (1 : ℝ) <
          Real.exp
            (c * (Real.sqrt α / Real.log (1 / α)) *
              Real.sqrt (Real.log (N : ℝ))) := by
      have hmono := Real.exp_lt_exp.mpr hargpos
      simpa using hmono
    have hlreal : (1 : ℝ) < (l : ℝ) := lt_of_lt_of_le hexp_gt1 hlexp
    have hlgt1 : 1 < l := by exact_mod_cast hlreal
    rcases hAP with ⟨x, d, hd, hit⟩
    have hmem0 := hit 0 (by omega)
    have hmem1 := hit 1 hlgt1
    simp [Audit.A3491s24.intSumset] at hmem0 hmem1
    have hdz : d = 0 := by omega
    have hcontr : False := hd hdz
    cases hcontr

end Sub.S3491s24
