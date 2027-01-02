import Mathlib
import Audit.A10232
import Audit.A10232s25

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10232s25

open Finset

private lemma high_card_eq {p : ℕ} (x : Fin p → ℝ) (σ : ℝ) (hord : Audit.A10232.ordered x) :
    ∀ i : Fin p, i ∈ Audit.A10232.high x σ ↔ i.val < (Audit.A10232.high x σ).card := by
  have hdown : ∀ i j : Fin p, i.val ≤ j.val → j ∈ Audit.A10232.high x σ → i ∈ Audit.A10232.high x σ := by
    intro i j hij hj
    simp only [Audit.A10232.high, mem_filter, mem_univ, true_and] at hj ⊢
    exact lt_of_lt_of_le hj (hord hij)
  set S := (Audit.A10232.high x σ).card
  have heq : Audit.A10232.high x σ = univ.filter (fun i : Fin p => i.val < S) := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro i hi
      simp only [mem_filter, mem_univ, true_and]
      have hsub : univ.filter (fun j : Fin p => j.val ≤ i.val) ⊆ Audit.A10232.high x σ :=
        fun j hj => hdown j i (mem_filter.mp hj).2 hi
      have hcard : (univ.filter (fun j : Fin p => j.val ≤ i.val)).card = i.val + 1 := by
        have := Finset.card_bij (s := univ.filter (fun j : Fin p => j.val ≤ i.val))
          (t := range (i.val + 1)) (fun j _ => j.val)
          (fun j hj => mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hj).2))
          (fun j₁ _ j₂ _ h => Fin.ext h)
          (fun k hk => ⟨⟨k, lt_of_lt_of_le (mem_range.mp hk) (Nat.succ_le_of_lt i.isLt)⟩,
            mem_filter.mpr ⟨mem_univ _, Nat.lt_succ_iff.mp (mem_range.mp hk)⟩, rfl⟩)
        simpa using this
      have := Finset.card_le_card hsub
      omega
    · have hcard : (univ.filter (fun i : Fin p => i.val < S)).card = S := by
        have hSp : S ≤ p := by
          calc S = (Audit.A10232.high x σ).card := rfl
            _ ≤ (univ : Finset (Fin p)).card := Finset.card_le_univ _
            _ = p := by simp
        have := Finset.card_bij (s := univ.filter (fun i : Fin p => i.val < S))
          (t := range S) (fun j _ => j.val)
          (fun j hj => mem_range.mpr (mem_filter.mp hj).2)
          (fun j₁ _ j₂ _ h => Fin.ext h)
          (fun k hk => ⟨⟨k, lt_of_lt_of_le (mem_range.mp hk) hSp⟩,
            mem_filter.mpr ⟨mem_univ _, mem_range.mp hk⟩, rfl⟩)
        simpa using this
      omega
  intro i
  rw [heq]
  simp

private lemma proxy_split {p : ℕ} (x : Fin p → ℝ) (σ : ℝ) (hσ : 0 ≤ σ)
    (hord : Audit.A10232.ordered x) :
    let S := (Audit.A10232.high x σ).card
    Audit.A10232.proxy x σ =
      (S : ℝ) * σ ^ 2 + ∑ i ∈ univ.filter (fun i : Fin p => S ≤ i.val), x i ^ 2 := by
  intro S
  have hiff := high_card_eq x σ hord
  unfold Audit.A10232.proxy
  rw [← Finset.sum_add_sum_compl (Audit.A10232.high x σ)]
  congr 1
  · calc ∑ i ∈ Audit.A10232.high x σ, min (x i ^ 2) (σ ^ 2)
        = ∑ _i ∈ Audit.A10232.high x σ, σ ^ 2 := by
          refine Finset.sum_congr rfl fun i hi => ?_
          have hlt : σ < |x i| := (mem_filter.mp hi).2
          apply min_eq_right
          simpa [sq_abs] using sq_le_sq.mpr (by simpa [abs_of_nonneg hσ] using hlt.le)
      _ = (S : ℝ) * σ ^ 2 := by simp [S]
  · have hcompl : (Audit.A10232.high x σ)ᶜ = univ.filter (fun i : Fin p => S ≤ i.val) := by
      ext i
      simp only [mem_compl, mem_filter, mem_univ, true_and, hiff i, not_lt, S]
    rw [hcompl]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hnot : i ∉ Audit.A10232.high x σ := by
      rw [hiff i]; exact not_lt.mpr (mem_filter.mp hi).2
    simp only [Audit.A10232.high, mem_filter, mem_univ, true_and, not_lt] at hnot
    apply min_eq_left
    simpa [sq_abs] using sq_le_sq.mpr (by simpa [abs_of_nonneg hσ] using hnot)

-- Uniform C = 2 tail bound for all 0 < s ≤ 1
private lemma tail_sq_bound {p S : ℕ} (a : Fin p → ℝ) (R s : ℝ)
    (hs0 : 0 < s) (hs1 : s ≤ 1) (hR : 0 < R) (hS : 0 < S)
    (hdec : ∀ k : Fin p, |a k| ≤ R * ((k.val : ℝ) + 1) ^ (-(1 / s))) :
    ∑ k ∈ univ.filter (fun k : Fin p => S ≤ k.val), a k ^ 2 ≤
      2 * (R ^ 2 * (S : ℝ) ^ (-2 * (1 / s - 1 / 2))) := by
  have hexp_pos : 0 < 2 / s - 1 := by
    have : 2 ≤ 2 / s := by rw [le_div_iff₀ hs0]; linarith
    linarith
  have hterm : ∀ k : Fin p, S ≤ k.val →
      a k ^ 2 ≤ R ^ 2 * ((k.val : ℝ) + 1) ^ (-(2 / s)) := by
    intro k _
    have hpos : (0 : ℝ) < (k.val : ℝ) + 1 := by positivity
    have hsq := mul_self_le_mul_self (abs_nonneg (a k)) (hdec k)
    calc a k ^ 2 = |a k| * |a k| := by rw [← sq, sq_abs]
      _ ≤ (R * ((k.val : ℝ) + 1) ^ (-(1 / s))) * (R * ((k.val : ℝ) + 1) ^ (-(1 / s))) := hsq
      _ = R ^ 2 * (((k.val : ℝ) + 1) ^ (-(1 / s)) * ((k.val : ℝ) + 1) ^ (-(1 / s))) := by ring
      _ = R ^ 2 * ((k.val : ℝ) + 1) ^ (-(1 / s) + -(1 / s)) := by rw [← Real.rpow_add hpos]
      _ = R ^ 2 * ((k.val : ℝ) + 1) ^ (-(2 / s)) := by congr 2; ring
  have hsum_le : ∑ k ∈ univ.filter (fun k : Fin p => S ≤ k.val), a k ^ 2 ≤
      R ^ 2 * ∑ k ∈ Finset.Ico S p, ((k : ℝ) + 1) ^ (-(2 / s)) := by
    rw [Finset.mul_sum]
    calc ∑ k ∈ univ.filter (fun k : Fin p => S ≤ k.val), a k ^ 2
        ≤ ∑ k ∈ univ.filter (fun k : Fin p => S ≤ k.val), R ^ 2 * ((k.val : ℝ) + 1) ^ (-(2 / s)) :=
          Finset.sum_le_sum fun k hk => hterm k (mem_filter.mp hk).2
      _ = ∑ k ∈ Finset.Ico S p, R ^ 2 * ((k : ℝ) + 1) ^ (-(2 / s)) := by
          refine Finset.sum_bij (fun k _ => k.val) ?_ ?_ ?_ ?_
          · intro k hk; exact mem_Ico.mpr ⟨(mem_filter.mp hk).2, k.isLt⟩
          · intro k₁ _ k₂ _ h; exact Fin.ext h
          · intro m hm
            exact ⟨⟨m, (mem_Ico.mp hm).2⟩, mem_filter.mpr ⟨mem_univ _, (mem_Ico.mp hm).1⟩, rfl⟩
          · intro _ _; rfl
  -- telescoping upper bound: (k+1)^(-2/s) <= (1/(2/s - 1)) * (k^(1-2/s) - (k+1)^(1-2/s)) for k >= 1
  have htele : ∀ k : ℕ, 1 ≤ k →
      ((k : ℝ) + 1) ^ (-(2 / s)) ≤
        ((k : ℝ) ^ (1 - 2 / s) - ((k : ℝ) + 1) ^ (1 - 2 / s)) / (2 / s - 1) := by
    intro k hk
    have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    have hlt : (k : ℝ) < (k : ℝ) + 1 := by linarith
    have hderiv : ∀ x ∈ Set.Icc (k : ℝ) ((k : ℝ) + 1),
        HasDerivAt (fun t : ℝ => -t ^ (1 - 2 / s) / (2 / s - 1)) (x ^ (-(2 / s))) x := by
      intro x hx
      have hxpos : 0 < x := lt_of_lt_of_le hkpos hx.1
      have h1 := Real.hasDerivAt_rpow_const (p := 1 - 2 / s) (Or.inl hxpos.ne')
      have h2 := (h1.neg).div_const (2 / s - 1)
      convert h2 using 1
      have : 1 - 2 / s - 1 = -(2 / s) := by ring
      rw [this]
      have h2s : 2 - s ≠ 0 := by linarith
      field_simp [hexp_pos.ne', h2s]
      ring
    obtain ⟨c, hc, hmv⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ => -t ^ (1 - 2 / s) / (2 / s - 1))
      (fun x => x ^ (-(2 / s))) hlt
      (fun x hx => (hderiv x hx).continuousAt.continuousWithinAt)
      (fun x hx => hderiv x (Set.Ioo_subset_Icc_self hx))
    have hmono : ((k : ℝ) + 1) ^ (-(2 / s)) ≤ c ^ (-(2 / s)) :=
      Real.rpow_le_rpow_of_nonpos (lt_trans hkpos hc.1) hc.2.le (by have := div_pos (by norm_num : (0 : ℝ) < 2) hs0; linarith)
    calc ((k : ℝ) + 1) ^ (-(2 / s))
        ≤ c ^ (-(2 / s)) := hmono
      _ = (-((k : ℝ) + 1) ^ (1 - 2 / s) / (2 / s - 1) - -(k : ℝ) ^ (1 - 2 / s) / (2 / s - 1)) /
            ((k : ℝ) + 1 - (k : ℝ)) := hmv
      _ = ((k : ℝ) ^ (1 - 2 / s) - ((k : ℝ) + 1) ^ (1 - 2 / s)) / (2 / s - 1) := by ring
  have hIco : ∑ k ∈ Finset.Ico S p, ((k : ℝ) + 1) ^ (-(2 / s)) ≤
      (S : ℝ) ^ (1 - 2 / s) / (2 / s - 1) := by
    by_cases hSp : S ≤ p
    · calc ∑ k ∈ Finset.Ico S p, ((k : ℝ) + 1) ^ (-(2 / s))
          ≤ ∑ k ∈ Finset.Ico S p,
              (((k : ℝ) ^ (1 - 2 / s) - ((k : ℝ) + 1) ^ (1 - 2 / s)) / (2 / s - 1)) :=
            Finset.sum_le_sum fun k hk => htele k (le_trans hS (mem_Ico.mp hk).1)
        _ = (∑ k ∈ Finset.Ico S p, ((k : ℝ) ^ (1 - 2 / s) - ((k : ℝ) + 1) ^ (1 - 2 / s))) /
              (2 / s - 1) := by rw [← Finset.sum_div]
        _ = ((S : ℝ) ^ (1 - 2 / s) - (p : ℝ) ^ (1 - 2 / s)) / (2 / s - 1) := by
            congr 1
            have := Finset.sum_Ico_sub (f := fun k : ℕ => -((k : ℝ) ^ (1 - 2 / s))) hSp
            have heq : ∑ k ∈ Finset.Ico S p, ((k : ℝ) ^ (1 - 2 / s) - ((k : ℝ) + 1) ^ (1 - 2 / s)) =
                ∑ k ∈ Finset.Ico S p, (-((k + 1 : ℕ) : ℝ) ^ (1 - 2 / s) - -((k : ℝ) ^ (1 - 2 / s))) := by
              refine Finset.sum_congr rfl fun k _ => by push_cast; ring
            rw [heq, this]; ring
        _ ≤ (S : ℝ) ^ (1 - 2 / s) / (2 / s - 1) := by
            apply div_le_div_of_nonneg_right _ hexp_pos.le
            have : 0 ≤ (p : ℝ) ^ (1 - 2 / s) := Real.rpow_nonneg (Nat.cast_nonneg p) _
            linarith
    · rw [Finset.Ico_eq_empty_of_le (by omega), Finset.sum_empty]
      exact div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg S) _) hexp_pos.le
  have h1le : (1 : ℝ) ≤ 2 / s - 1 := by
    have : 2 ≤ 2 / s := by rw [le_div_iff₀ hs0]; linarith
    linarith
  have hdiv_le : (S : ℝ) ^ (1 - 2 / s) / (2 / s - 1) ≤ (S : ℝ) ^ (1 - 2 / s) :=
    div_le_self (Real.rpow_nonneg (Nat.cast_nonneg S) _) h1le
  have hexp_eq : 1 - 2 / s = -2 * (1 / s - 1 / 2) := by ring
  calc ∑ k ∈ univ.filter (fun k : Fin p => S ≤ k.val), a k ^ 2
      ≤ R ^ 2 * ∑ k ∈ Finset.Ico S p, ((k : ℝ) + 1) ^ (-(2 / s)) := hsum_le
    _ ≤ R ^ 2 * ((S : ℝ) ^ (1 - 2 / s) / (2 / s - 1)) :=
        mul_le_mul_of_nonneg_left hIco (sq_nonneg R)
    _ ≤ R ^ 2 * (S : ℝ) ^ (1 - 2 / s) :=
        mul_le_mul_of_nonneg_left hdiv_le (sq_nonneg R)
    _ = R ^ 2 * (S : ℝ) ^ (-2 * (1 / s - 1 / 2)) := by rw [hexp_eq]
    _ ≤ 2 * (R ^ 2 * (S : ℝ) ^ (-2 * (1 / s - 1 / 2))) := by
        have : 0 ≤ R ^ 2 * (S : ℝ) ^ (-2 * (1 / s - 1 / 2)) := by positivity
        linarith

theorem solution : Audit.A10232.claim_25 ↔ Audit.A10232s25.claim_1 := by
  constructor
  · intro h
    obtain ⟨C0, hC0, _⟩ := h 1
    refine ⟨max C0 2, lt_of_lt_of_le (by norm_num) (le_max_right _ _), fun p _ β a R s σ hR hs0 hs1 hσ hsorted hdec S hS hSp r hr => ?_⟩
    obtain ⟨⟨π, hπeq⟩, hπord⟩ := hsorted
    have hperm_sum : ∑ i : Fin p, min (β i ^ 2) (σ ^ 2) = ∑ k : Fin p, min (a k ^ 2) (σ ^ 2) := by
      rw [← Equiv.sum_comp π (fun i => min (β i ^ 2) (σ ^ 2))]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hπeq k, sq_abs]
    have hord_a : Audit.A10232.ordered a := by
      intro i j hij
      have hnn : ∀ k, 0 ≤ a k := fun k => by rw [hπeq k]; exact abs_nonneg _
      dsimp only
      rw [abs_of_nonneg (hnn i), abs_of_nonneg (hnn j)]
      rcases lt_or_eq_of_le hij with hlt | heq
      · exact hπord i j hlt
      · rw [heq]
    have hcard_a : (Audit.A10232.high a σ).card = S := by
      rw [hS]
      refine Finset.card_bij (fun k _ => π k) ?_ ?_ ?_
      · intro k hk
        simp only [Audit.A10232.high, mem_filter, mem_univ, true_and] at hk ⊢
        have hnn : 0 ≤ a k := by rw [hπeq k]; exact abs_nonneg _
        rwa [abs_of_nonneg hnn, hπeq k] at hk
      · intro k₁ _ k₂ _ h; exact π.injective h
      · intro i hi
        refine ⟨π.symm i, ?_, π.apply_symm_apply i⟩
        simp only [Audit.A10232.high, mem_filter, mem_univ, true_and] at hi ⊢
        have hnn : 0 ≤ a (π.symm i) := by rw [hπeq]; exact abs_nonneg _
        rw [abs_of_nonneg hnn, hπeq, π.apply_symm_apply]; exact hi
    have hsplit := proxy_split a σ hσ.le hord_a
    rw [hcard_a] at hsplit
    have hpart1 : ∑ i : Fin p, min (β i ^ 2) (σ ^ 2) =
        (S : ℝ) * σ ^ 2 + ∑ k : Fin p, if S ≤ k.val then a k ^ 2 else 0 := by
      rw [hperm_sum]
      simpa [Audit.A10232.proxy, Finset.sum_filter] using hsplit
    refine ⟨hpart1, ?_⟩
    rw [hpart1, show ∑ k : Fin p, (if S ≤ k.val then a k ^ 2 else 0) =
      ∑ k ∈ univ.filter (fun k : Fin p => S ≤ k.val), a k ^ 2 from (Finset.sum_filter _ _).symm]
    have hdec' : ∀ k : Fin p, |a k| ≤ R * ((k.val : ℝ) + 1) ^ (-(1 / s)) := fun k => by
      have hnn : 0 ≤ a k := by rw [hπeq k]; exact abs_nonneg _
      rw [abs_of_nonneg hnn]
      simpa [neg_div] using hdec k
    have htail := tail_sq_bound a R s hs0 hs1 hR hSp hdec'
    rw [hr]
    have hpos1 : 0 ≤ (S : ℝ) * σ ^ 2 := by positivity
    have hpos2 : 0 ≤ R ^ 2 * (S : ℝ) ^ (-2 * (1 / s - 1 / 2)) :=
      mul_nonneg (sq_nonneg R) (Real.rpow_nonneg (Nat.cast_nonneg S) _)
    have h2le : (2 : ℝ) ≤ max C0 2 := le_max_right _ _
    have hmul : 2 * ((S : ℝ) * σ ^ 2 + R ^ 2 * (S : ℝ) ^ (-2 * (1 / s - 1 / 2))) ≤
        max C0 2 * ((S : ℝ) * σ ^ 2 + R ^ 2 * (S : ℝ) ^ (-2 * (1 / s - 1 / 2))) :=
      mul_le_mul_of_nonneg_right h2le (add_nonneg hpos1 hpos2)
    have hrpow : (S : ℝ).rpow (-2 * (1 / s - 1 / 2)) = (S : ℝ) ^ (-2 * (1 / s - 1 / 2)) := rfl
    rw [hrpow]
    linarith [htail, hpos1, hmul]
  · rintro ⟨C, hCpos, hC⟩ s
    refine ⟨max C 2, lt_of_lt_of_le hCpos (le_max_left _ _), fun {p} x R σ hs0 hs1 hR hσ hord hdec => ?_⟩
    dsimp only
    have hsplit := proxy_split x σ hσ hord
    refine ⟨hsplit, fun hSp => ?_⟩
    by_cases hσpos : 0 < σ
    · have hppos : 0 < p := by
        have : (Audit.A10232.high x σ).card ≤ p := by
          simpa using Finset.card_le_univ (Audit.A10232.high x σ)
        omega
      let a : Fin p → ℝ := fun k => |x k|
      have hsorted : Audit.A10232s25.IsSortedAbs x a :=
        ⟨⟨Equiv.refl _, fun _ => rfl⟩, fun i j hij => hord hij.le⟩
      have hdec' : ∀ k : Fin p, a k ≤ R * Real.rpow (((k.val + 1 : ℕ) : ℝ)) ((-1 : ℝ) / s) := fun k => by
        simpa [a, neg_div] using hdec k
      have hres := (hC p hppos x a R s σ hR hs0 hs1 hσpos hsorted hdec'
        (Audit.A10232.high x σ).card rfl hSp (Audit.A10232.decayExp s) rfl).2
      have hnonneg : 0 ≤ ((Audit.A10232.high x σ).card : ℝ) * σ ^ 2 + Audit.A10232.biasTerm s R (Audit.A10232.high x σ).card := by
        unfold Audit.A10232.biasTerm
        exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
          (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
      exact hres.trans (mul_le_mul_of_nonneg_right (le_max_left C 2) hnonneg)
    · have hσ0 : σ = 0 := le_antisymm (le_of_not_gt hσpos) hσ
      subst hσ0
      have : Audit.A10232.proxy x 0 = 0 := by
        unfold Audit.A10232.proxy
        refine Finset.sum_eq_zero fun i _ => ?_
        have : min (x i ^ 2) ((0 : ℝ) ^ 2) = 0 := by
          rw [zero_pow (by decide : 2 ≠ 0)]
          exact min_eq_right (sq_nonneg (x i))
        exact this
      rw [this]
      have hnonneg : 0 ≤ ((Audit.A10232.high x 0).card : ℝ) * 0 ^ 2 + Audit.A10232.biasTerm s R (Audit.A10232.high x 0).card := by
        unfold Audit.A10232.biasTerm
        have : 0 ≤ R ^ 2 * ((Audit.A10232.high x 0).card : ℝ) ^ (-2 * Audit.A10232.decayExp s) :=
          mul_nonneg (sq_nonneg R) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
        linarith
      exact mul_nonneg (le_trans zero_le_two (le_max_right C 2)) hnonneg

end Sub.S10232s25
