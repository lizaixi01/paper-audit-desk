import Mathlib
import Audit.A2601
import Audit.A2601s6

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2601s6

theorem solution : Audit.A2601.claim_6 ↔ Audit.A2601s6.claim_1 := by
  have zeta_nat_eq : ∀ k : ℕ, 1 < k →
      riemannZeta (k : ℂ) = ((∑' m : ℕ, (((m : ℝ) + 1) ^ k)⁻¹ : ℝ) : ℂ) := by
    intro k hk
    have hk' : 1 < ((k : ℕ) : ℂ).re := by
      rw [Complex.natCast_re]
      exact_mod_cast hk
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow hk']
    have h_congr : (∑' n : ℕ, (1 : ℂ) / (n + 1 : ℂ) ^ (k : ℂ)) =
        ∑' n : ℕ, (((((n : ℝ) + 1) ^ k)⁻¹ : ℝ) : ℂ) := by
      refine tsum_congr fun n => ?_
      rw [Complex.cpow_natCast, one_div]
      push_cast
      rfl
    have h_sum : Summable (fun n : ℕ => (((n : ℝ) + 1) ^ k)⁻¹) := by
      have h1 : Summable (fun n : ℕ => ((n : ℝ) ^ k)⁻¹) := Real.summable_nat_pow_inv.mpr hk
      have h2 := (summable_nat_add_iff 1).mpr h1
      simpa only [Nat.cast_add, Nat.cast_one] using h2
    rw [h_congr]
    exact (h_sum.hasSum.map Complex.ofRealHom.toAddMonoidHom Complex.continuous_ofReal).tsum_eq
  have hL6 : (riemannZeta 6 / (riemannZeta 2 * riemannZeta 3)).re =
      (∑' m : ℕ, (((m : ℝ) + 1) ^ 6)⁻¹) /
        ((∑' m : ℕ, (((m : ℝ) + 1) ^ 2)⁻¹) *
          (∑' m : ℕ, (((m : ℝ) + 1) ^ 3)⁻¹)) := by
    rw [show (2 : ℂ) = ((2 : ℕ) : ℂ) from by norm_num, zeta_nat_eq 2 (by norm_num)]
    rw [show (3 : ℂ) = ((3 : ℕ) : ℂ) from by norm_num, zeta_nat_eq 3 (by norm_num)]
    rw [show (6 : ℂ) = ((6 : ℕ) : ℂ) from by norm_num, zeta_nat_eq 6 (by norm_num)]
    rw [← Complex.ofReal_mul, ← Complex.ofReal_div, Complex.ofReal_re]
  have h_prod_cast : ∀ (D : ℕ) (b : Fin D → ℕ),
      ((Finset.prod (Finset.univ : Finset (Fin D)) (fun i => b i ^ Nat.totient (b i)) : ℕ) : ℝ) =
        ∏ i : Fin D, (b i : ℝ) ^ (Nat.totient (b i)) := by
    intro D b
    rw [Nat.cast_prod]
    exact Finset.prod_congr rfl fun i _ => Nat.cast_pow (b i) (Nat.totient (b i))
  have h_prod_ge1 : ∀ (D : ℕ) (b : Fin D → ℕ), (∀ i, 0 < b i) →
      (1 : ℝ) ≤ ∏ i : Fin D, (b i : ℝ) ^ (Nat.totient (b i)) := by
    intro D b hpos
    rw [← h_prod_cast D b]
    have hnat : 0 < Finset.prod (Finset.univ : Finset (Fin D)) (fun i => b i ^ Nat.totient (b i)) :=
      Finset.prod_pos fun i _ => pow_pos (hpos i) _
    exact_mod_cast hnat
  have h_den_pos : ∀ D : ℕ, 2 ≤ D → (0 : ℝ) < (D : ℝ) ^ 2 * Real.log (D : ℝ) := by
    intro D hD
    have h1 : (0 : ℝ) < (D : ℝ) ^ 2 := pow_pos (Nat.cast_pos.mpr (by omega)) 2
    have h2 : (0 : ℝ) < Real.log (D : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < D))
    exact mul_pos h1 h2
  have h_den_nn : ∀ D : ℕ, (0 : ℝ) ≤ (D : ℝ) ^ 2 * Real.log (D : ℝ) := by
    intro D
    rcases Nat.eq_zero_or_pos D with rfl | hD
    · rw [Nat.cast_zero, Real.log_zero, mul_zero]
    · exact mul_nonneg (sq_nonneg (D : ℝ)) (Real.log_nonneg (by exact_mod_cast hD))
  let C : ℝ :=
    (1 / 2 : ℝ) *
      ((∑' m : ℕ, (((m : ℝ) + 1) ^ 6)⁻¹) /
        ((∑' m : ℕ, (((m : ℝ) + 1) ^ 2)⁻¹) *
          (∑' m : ℕ, (((m : ℝ) + 1) ^ 3)⁻¹)))
  change (∀ ε : ℝ, 0 < ε → ∃ D₀ : ℕ, ∀ (D : ℕ) (b : Fin D → ℕ),
      D₀ ≤ D → Function.Injective b → (∀ i, 1 ≤ b i) →
      Real.exp ((C - ε) * ((D : ℝ) ^ 2 * Real.log (D : ℝ))) ≤
        ∏ i : Fin D, (b i : ℝ) ^ (Nat.totient (b i))) ↔
    (∃ ε : ℕ → ℝ,
      Filter.Tendsto ε Filter.atTop (nhds (0 : ℝ)) ∧
        ∀ D : ℕ, ∀ b : Fin D → ℕ,
          Function.Injective b →
          (∀ i : Fin D, 0 < b i) →
          ((Finset.prod (Finset.univ : Finset (Fin D)) (fun i => b i ^ Nat.totient (b i)) : ℕ) : ℝ) ≥
            Real.exp
              (((1 / 2 : ℝ) * (riemannZeta 6 / (riemannZeta 2 * riemannZeta 3)).re + ε D) *
                (D : ℝ) ^ 2 * Real.log (D : ℝ)))
  rw [hL6]
  constructor
  · intro h6
    let val : (D : ℕ) → (Fin D → ℕ) → ℝ := fun D b =>
      Real.log (∏ i : Fin D, (b i : ℝ) ^ (Nat.totient (b i))) /
        ((D : ℝ) ^ 2 * Real.log (D : ℝ)) - C
    let T : ℕ → Set ℝ := fun D =>
      {x : ℝ | ∃ b : Fin D → ℕ, Function.Injective b ∧ (∀ i, 1 ≤ b i) ∧ x = val D b}
    have hT_ne : ∀ D : ℕ, (T D).Nonempty := fun D =>
      ⟨val D (fun i => i.1 + 1), fun i => i.1 + 1,
        fun _ _ hij => Fin.ext (Nat.succ.inj hij),
        fun i => Nat.succ_le_succ (Nat.zero_le i.1), rfl⟩
    have hT_bdd : ∀ D : ℕ, 2 ≤ D → BddBelow (T D) := by
      intro D hD
      refine ⟨-C, ?_⟩
      rintro x ⟨b, _, hpos, rfl⟩
      have hlog_nn : (0 : ℝ) ≤ Real.log (∏ i : Fin D, (b i : ℝ) ^ (Nat.totient (b i))) :=
        Real.log_nonneg (h_prod_ge1 D b hpos)
      have hdiv_nn : (0 : ℝ) ≤ Real.log (∏ i : Fin D, (b i : ℝ) ^ (Nat.totient (b i))) /
          ((D : ℝ) ^ 2 * Real.log (D : ℝ)) :=
        div_nonneg hlog_nn (le_of_lt (h_den_pos D hD))
      show -C ≤ Real.log (∏ i : Fin D, (b i : ℝ) ^ (Nat.totient (b i))) /
          ((D : ℝ) ^ 2 * Real.log (D : ℝ)) - C
      linarith
    let ε : ℕ → ℝ := fun D => if 2 ≤ D then min 0 (sInf (T D)) else 0
    refine ⟨ε, ?_, ?_⟩
    · rw [Metric.tendsto_atTop]
      intro δ hδ
      obtain ⟨D₀, hD₀⟩ := h6 (δ / 2) (half_pos hδ)
      refine ⟨max D₀ 2, fun D hD => ?_⟩
      have hD_ge0 : D₀ ≤ D := le_trans (le_max_left D₀ 2) hD
      have hD_ge2 : 2 ≤ D := le_trans (le_max_right D₀ 2) hD
      have hε_eq : ε D = min 0 (sInf (T D)) := if_pos hD_ge2
      have h_lb : -(δ / 2) ≤ sInf (T D) := by
        refine le_csInf (hT_ne D) ?_
        rintro x ⟨b, hinj, hpos, rfl⟩
        have hb := hD₀ D b hD_ge0 hinj hpos
        have hlog : (C - δ / 2) * ((D : ℝ) ^ 2 * Real.log (D : ℝ)) ≤
            Real.log (∏ i : Fin D, (b i : ℝ) ^ (Nat.totient (b i))) := by
          have := Real.log_le_log (Real.exp_pos _) hb
          rwa [Real.log_exp] at this
        have hdiv : C - δ / 2 ≤
            Real.log (∏ i : Fin D, (b i : ℝ) ^ (Nat.totient (b i))) /
              ((D : ℝ) ^ 2 * Real.log (D : ℝ)) :=
          (le_div_iff₀ (h_den_pos D hD_ge2)).mpr hlog
        show -(δ / 2) ≤ Real.log (∏ i : Fin D, (b i : ℝ) ^ (Nat.totient (b i))) /
            ((D : ℝ) ^ 2 * Real.log (D : ℝ)) - C
        linarith
      have hε_lb : -(δ / 2) ≤ ε D := by
        rw [hε_eq]
        exact le_min (by linarith) h_lb
      have hε_ub : ε D ≤ 0 := by
        rw [hε_eq]
        exact min_le_left 0 _
      rw [Real.dist_eq, sub_zero, abs_lt]
      constructor <;> linarith
    · intro D b hinj hpos
      rw [ge_iff_le, h_prod_cast D b]
      change Real.exp ((C + ε D) * (D : ℝ) ^ 2 * Real.log (D : ℝ)) ≤
        ∏ i : Fin D, (b i : ℝ) ^ (Nat.totient (b i))
      by_cases hD2 : 2 ≤ D
      · have hε_le : ε D ≤ val D b := by
          have hε_eq : ε D = min 0 (sInf (T D)) := if_pos hD2
          rw [hε_eq]
          exact le_trans (min_le_right 0 _) (csInf_le (hT_bdd D hD2) ⟨b, hinj, hpos, rfl⟩)
        have hC_le : C + ε D ≤
            Real.log (∏ i : Fin D, (b i : ℝ) ^ (Nat.totient (b i))) /
              ((D : ℝ) ^ 2 * Real.log (D : ℝ)) := by
          have hval_eq : val D b =
              Real.log (∏ i : Fin D, (b i : ℝ) ^ (Nat.totient (b i))) /
                ((D : ℝ) ^ 2 * Real.log (D : ℝ)) - C := rfl
          linarith
        have hmul : (C + ε D) * ((D : ℝ) ^ 2 * Real.log (D : ℝ)) ≤
            Real.log (∏ i : Fin D, (b i : ℝ) ^ (Nat.totient (b i))) :=
          (le_div_iff₀ (h_den_pos D hD2)).mp hC_le
        have hP_pos : (0 : ℝ) < ∏ i : Fin D, (b i : ℝ) ^ (Nat.totient (b i)) :=
          lt_of_lt_of_le zero_lt_one (h_prod_ge1 D b hpos)
        calc Real.exp ((C + ε D) * (D : ℝ) ^ 2 * Real.log (D : ℝ))
            = Real.exp ((C + ε D) * ((D : ℝ) ^ 2 * Real.log (D : ℝ))) := by rw [mul_assoc]
          _ ≤ Real.exp (Real.log (∏ i : Fin D, (b i : ℝ) ^ (Nat.totient (b i)))) :=
              Real.exp_le_exp.mpr hmul
          _ = ∏ i : Fin D, (b i : ℝ) ^ (Nat.totient (b i)) := Real.exp_log hP_pos
      · have hlog0 : Real.log (D : ℝ) = 0 := by
          have hD_lt : D = 0 ∨ D = 1 := by omega
          rcases hD_lt with rfl | rfl
          · rw [Nat.cast_zero, Real.log_zero]
          · rw [Nat.cast_one, Real.log_one]
        rw [hlog0, mul_zero, Real.exp_zero]
        exact h_prod_ge1 D b hpos
  · rintro ⟨ε, hε, h1⟩ δ hδ
    rw [Metric.tendsto_atTop] at hε
    obtain ⟨D₀, hD₀⟩ := hε δ hδ
    refine ⟨D₀, fun D b hD hinj hpos => ?_⟩
    have hdist : |ε D| < δ := by
      have := hD₀ D hD
      rwa [Real.dist_eq, sub_zero] at this
    have hε_lb : -δ ≤ ε D := le_of_lt (abs_lt.mp hdist).1
    have hmul : (C - δ) * ((D : ℝ) ^ 2 * Real.log (D : ℝ)) ≤
        (C + ε D) * (D : ℝ) ^ 2 * Real.log (D : ℝ) := by
      calc (C - δ) * ((D : ℝ) ^ 2 * Real.log (D : ℝ))
          ≤ (C + ε D) * ((D : ℝ) ^ 2 * Real.log (D : ℝ)) :=
            mul_le_mul_of_nonneg_right (by linarith) (h_den_nn D)
        _ = (C + ε D) * (D : ℝ) ^ 2 * Real.log (D : ℝ) := by rw [mul_assoc]
    have hbound := h1 D b hinj hpos
    rw [ge_iff_le, h_prod_cast D b] at hbound
    exact le_trans (Real.exp_le_exp.mpr hmul) hbound

end Sub.S2601s6
