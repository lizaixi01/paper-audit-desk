import Mathlib
import Audit.A3308
import Audit.A3308s15

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3308s15

theorem solution : Audit.A3308.claim_15 ↔ Audit.A3308s15.claim_1 := by
  constructor
  · intro h m n hm hn lam hpos
    haveI : NeZero m := ⟨by omega⟩
    haveI : NeZero n := ⟨by omega⟩
    obtain ⟨hmono, hconv, himg⟩ := h m n lam hpos
    have hfun : Audit.A3308.fR lam 2 = Audit.A3308s15.fRatio m n lam 2 := by
      funext t
      rfl
    have hln : Audit.A3308.lnR lam 2 =
        fun t => Real.log (Audit.A3308s15.fRatio m n lam 2 t) := by
      funext t
      rfl
    rw [hfun] at hmono himg
    rw [hln] at hconv
    have hFpos : ∀ t : ℝ, 0 < t → 0 < Audit.A3308s15.fRatio m n lam 2 t := by
      intro t ht
      unfold Audit.A3308s15.fRatio Audit.A3308s15.alphaVec Audit.A3308s15.betaVec
      apply div_pos
      · apply mul_pos
        · apply Finset.prod_pos
          intro i _
          apply Real.Gamma_pos_of_pos
          have hsum : 0 < ∑ j : Fin n, lam i j :=
            Finset.sum_pos (fun j _ => hpos i j) ⟨⟨0, hn⟩, Finset.mem_univ _⟩
          have hmul := mul_pos hsum ht
          linarith
        · apply Finset.prod_pos
          intro j _
          apply Real.Gamma_pos_of_pos
          have hsum : 0 < ∑ i : Fin m, lam i j :=
            Finset.sum_pos (fun i _ => hpos i j) ⟨⟨0, hm⟩, Finset.mem_univ _⟩
          have hmul := mul_pos hsum ht
          linarith
      · apply Real.rpow_pos_of_pos
        apply Finset.prod_pos
        intro i _
        apply Finset.prod_pos
        intro j _
        apply Real.Gamma_pos_of_pos
        have hmul := mul_pos (hpos i j) ht
        linarith
    have hlogle : ∀ u v : ℝ, 0 < u → 0 < v → u ≤ v →
        Real.log (Audit.A3308s15.fRatio m n lam 2 u) ≤
          Real.log (Audit.A3308s15.fRatio m n lam 2 v) := by
      intro u v hu hv huv
      exact Real.log_le_log (hFpos u hu) (hmono hu hv huv)
    refine ⟨?_, hconv, himg⟩
    intro a ha b hb hab
    have ha0 : (0 : ℝ) < a := ha
    have hb0 : (0 : ℝ) < b := hb
    have hle : Audit.A3308s15.fRatio m n lam 2 a ≤
        Audit.A3308s15.fRatio m n lam 2 b := hmono ha hb hab.le
    refine lt_of_le_of_ne hle ?_
    intro heqF
    have hGeq : Real.log (Audit.A3308s15.fRatio m n lam 2 a) =
        Real.log (Audit.A3308s15.fRatio m n lam 2 b) := by rw [heqF]
    have hFa1 : (1 : ℝ) < Audit.A3308s15.fRatio m n lam 2 a := by
      have hmem : Audit.A3308s15.fRatio m n lam 2 a ∈ Set.Ioi (1 : ℝ) := by
        rw [← himg]
        exact ⟨a, ha, rfl⟩
      exact hmem
    have hlogapos : 0 < Real.log (Audit.A3308s15.fRatio m n lam 2 a) :=
      Real.log_pos hFa1
    have hexp : Real.exp (Real.log (Audit.A3308s15.fRatio m n lam 2 a) / 2) ∈
        Audit.A3308s15.fRatio m n lam 2 '' Set.Ioi (0 : ℝ) := by
      rw [himg]
      show Real.exp (Real.log (Audit.A3308s15.fRatio m n lam 2 a) / 2) ∈ Set.Ioi (1 : ℝ)
      rw [Set.mem_Ioi, Real.one_lt_exp_iff]
      linarith
    obtain ⟨t, htmem, htEq⟩ := hexp
    have ht0 : (0 : ℝ) < t := htmem
    have hGt : Real.log (Audit.A3308s15.fRatio m n lam 2 t) =
        Real.log (Audit.A3308s15.fRatio m n lam 2 a) / 2 := by
      rw [htEq]
      exact Real.log_exp _
    by_cases htb : b ≤ t
    · have hle2 := hlogle b t hb0 ht0 htb
      linarith
    · push_neg at htb
      by_cases hta : a ≤ t
      · have h1 := hlogle a t ha0 ht0 hta
        have h2 := hlogle t b ht0 hb0 htb.le
        linarith
      · push_neg at hta
        have hGt_le : Real.log (Audit.A3308s15.fRatio m n lam 2 t) ≤
            Real.log (Audit.A3308s15.fRatio m n lam 2 a) :=
          hlogle t a ht0 ha0 hta.le
        have hbt : (0 : ℝ) < b - t := sub_pos.mpr htb
        have hwtpos : (0 : ℝ) < (b - a) / (b - t) :=
          div_pos (sub_pos.mpr hab) hbt
        have hwbpos : (0 : ℝ) < (a - t) / (b - t) :=
          div_pos (sub_pos.mpr hta) hbt
        have hsum : (b - a) / (b - t) + (a - t) / (b - t) = 1 := by
          rw [← add_div]
          have hnum : b - a + (a - t) = b - t := by ring
          rw [hnum]
          exact div_self (ne_of_gt hbt)
        have hcomb : ((b - a) / (b - t)) • t + ((a - t) / (b - t)) • b = a := by
          simp only [smul_eq_mul]
          field_simp
          ring
        have hconvineq := hconv.2 htmem hb hwtpos.le hwbpos.le hsum
        rw [hcomb] at hconvineq
        simp only [smul_eq_mul] at hconvineq
        rw [← hGeq] at hconvineq
        have hwt_le : ((b - a) / (b - t)) *
            Real.log (Audit.A3308s15.fRatio m n lam 2 t) ≤
            ((b - a) / (b - t)) *
              Real.log (Audit.A3308s15.fRatio m n lam 2 a) :=
          mul_le_mul_of_nonneg_left hGt_le hwtpos.le
        have hsumGa : ((b - a) / (b - t)) *
              Real.log (Audit.A3308s15.fRatio m n lam 2 a) +
            ((a - t) / (b - t)) *
              Real.log (Audit.A3308s15.fRatio m n lam 2 a) =
            Real.log (Audit.A3308s15.fRatio m n lam 2 a) := by
          rw [← add_mul, hsum, one_mul]
        have heqwt : ((b - a) / (b - t)) *
              Real.log (Audit.A3308s15.fRatio m n lam 2 t) =
            ((b - a) / (b - t)) *
              Real.log (Audit.A3308s15.fRatio m n lam 2 a) := by
          linarith
        have hGtEq : Real.log (Audit.A3308s15.fRatio m n lam 2 t) =
            Real.log (Audit.A3308s15.fRatio m n lam 2 a) :=
          mul_left_cancel₀ (ne_of_gt hwtpos) heqwt
        linarith
  · intro h m n _ _ lam hpos
    have hm : 0 < m := NeZero.pos m
    have hn : 0 < n := NeZero.pos n
    obtain ⟨hstrict, hconv, himg⟩ := h m n hm hn lam hpos
    have hfun : Audit.A3308.fR lam 2 = Audit.A3308s15.fRatio m n lam 2 := by
      funext t
      rfl
    have hln : Audit.A3308.lnR lam 2 =
        fun t => Real.log (Audit.A3308s15.fRatio m n lam 2 t) := by
      funext t
      rfl
    rw [hfun]
    rw [hln]
    exact ⟨hstrict.monotoneOn, hconv, himg⟩

end Sub.S3308s15
