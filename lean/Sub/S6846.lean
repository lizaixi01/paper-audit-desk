import Audit.A4832
import Audit.A4832s27

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S6846

open scoped Classical

private lemma mass_Cn_eq_mCyclic (n : ℕ) [NeZero n] :
    Audit.A4832.mass (Audit.A4832.Cn n) = Audit.A4832s27.mCyclic n := by
  unfold Audit.A4832.mass Audit.A4832s27.mCyclic
  rw [finsum_eq_sum_of_fintype]
  refine Fintype.sum_equiv Multiplicative.toAdd _ _ fun x => ?_
  rw [one_div]
  rfl

private lemma mCyclic_two : Audit.A4832s27.mCyclic 2 = 1 + 1 / 2 := by
  unfold Audit.A4832s27.mCyclic
  change ∑ a : Fin 2, (1 : ℝ) / (addOrderOf (a : ZMod 2) : ℝ) = 1 + 1 / 2
  rw [Fin.sum_univ_two]
  have h0 : addOrderOf (0 : ZMod 2) = 1 := addOrderOf_zero
  have h1 : addOrderOf (1 : ZMod 2) = 2 := by
    rw [ZMod.addOrderOf_one]
  change (1 : ℝ) / (addOrderOf (0 : ZMod 2) : ℝ) + (1 : ℝ) / (addOrderOf (1 : ZMod 2) : ℝ) = _
  rw [h0, h1]
  norm_num

private lemma mCyclic_two_mul (l : ℕ) [NeZero l] (hodd : Odd l) :
    Audit.A4832s27.mCyclic (2 * l) = Audit.A4832s27.mCyclic l * Audit.A4832s27.mCyclic 2 := by
  have hcop : Nat.Coprime 2 l := Nat.coprime_two_left.mpr hodd
  let e : ZMod (2 * l) ≃+ ZMod 2 × ZMod l := (ZMod.chineseRemainder hcop).toAddEquiv
  unfold Audit.A4832s27.mCyclic
  rw [Fintype.sum_equiv e _ (fun p : ZMod 2 × ZMod l => (1 : ℝ) / (addOrderOf p : ℝ)) (fun x => by
    congr 2
    exact (e.addOrderOf_eq x).symm)]
  rw [Fintype.sum_prod_type]
  have hmul : ∀ (a : ZMod 2) (b : ZMod l),
      addOrderOf (a, b) = addOrderOf a * addOrderOf b := by
    intro a b
    rw [Prod.addOrderOf]
    have ha : addOrderOf a ∣ 2 := by
      have := addOrderOf_dvd_card (x := a)
      rwa [ZMod.card] at this
    have hb : addOrderOf b ∣ l := by
      have := addOrderOf_dvd_card (x := b)
      rwa [ZMod.card] at this
    exact (hcop.coprime_dvd_left ha).coprime_dvd_right hb |>.lcm_eq_mul
  have hdiv : ∀ u v : ℝ, (1 : ℝ) / (u * v) = ((1 : ℝ) / u) * ((1 : ℝ) / v) := fun u v => by ring
  simp_rw [hmul, Nat.cast_mul, hdiv]
  rw [← Finset.sum_mul_sum]
  ring

theorem solution : Audit.A4832.claim_27 ↔ Audit.A4832s27.claim_1 := by
  constructor
  · intro h l hl hodd
    obtain ⟨h1, h2, h3, h4, h5⟩ := h l hodd
    have hm1 : Audit.A4832.mass (Audit.A4832.Cn l) = Audit.A4832s27.mCyclic l :=
      mass_Cn_eq_mCyclic l
    have hm2 : Audit.A4832.mass (Audit.A4832.Cn 2) = 1 + 1 / 2 := by
      rw [mass_Cn_eq_mCyclic 2, mCyclic_two]
    have hm2l : Audit.A4832.mass (Audit.A4832.Cn (2 * l)) = Audit.A4832s27.mCyclic (2 * l) :=
      mass_Cn_eq_mCyclic (2 * l)
    rw [hm1, hm2] at h2
    have hlt_l : Audit.A4832s27.mCyclic l < (2 / 3 : ℝ) * Real.sqrt (l : ℝ) := by linarith
    have hlt_2l : Audit.A4832s27.mCyclic (2 * l) < (3 / 4 : ℝ) * Real.sqrt ((2 * l : ℕ) : ℝ) := by
      rw [← hm2l, h1, hm1, hm2]
      linarith
    exact ⟨hlt_l, hlt_2l⟩
  · intro h l hodd
    have hl_ne : l ≠ 0 := by rintro rfl; simp at hodd
    haveI : NeZero l := ⟨hl_ne⟩
    have hl_pos : (0 : ℝ) < (l : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hl_ne)
    obtain ⟨hlt_l, _⟩ := h l hodd
    have hm1 : Audit.A4832.mass (Audit.A4832.Cn l) = Audit.A4832s27.mCyclic l :=
      mass_Cn_eq_mCyclic l
    have hm2 : Audit.A4832.mass (Audit.A4832.Cn 2) = 1 + 1 / 2 := by
      rw [mass_Cn_eq_mCyclic 2, mCyclic_two]
    have hm2l : Audit.A4832.mass (Audit.A4832.Cn (2 * l)) = Audit.A4832s27.mCyclic (2 * l) :=
      mass_Cn_eq_mCyclic (2 * l)
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [hm2l, hm1, mass_Cn_eq_mCyclic 2]
      exact mCyclic_two_mul l hodd
    · rw [hm1, hm2]
      linarith
    · ring
    · have h2l : ((2 * l : ℕ) : ℝ) = 2 * (l : ℝ) := by push_cast; ring
      rw [h2l, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2),
        mul_div_cancel_left₀ _ (Real.sqrt_ne_zero'.mpr (by norm_num))]
    · have hsq2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
      have hsq2l_pos : 0 < Real.sqrt ((2 * l : ℕ) : ℝ) := Real.sqrt_pos.mpr (by positivity)
      rw [div_lt_iff₀ hsq2_pos]
      have h43 : (4 : ℝ) / 3 < Real.sqrt 2 := by
        rw [Real.lt_sqrt (by norm_num)]
        norm_num
      nlinarith

end Sub.S6846
