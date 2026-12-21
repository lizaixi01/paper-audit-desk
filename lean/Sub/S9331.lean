import Mathlib
import Audit.A4247

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9331

open Finset
open Audit.A4247

theorem prove_claim_4 : Audit.A4247.claim_4 := by
  intro F _ _ _ A B hA hB
  classical
  by_contra hcon
  push_neg at hcon
  set q : ℝ := (Fintype.card F : ℝ) with hqdef
  set u : ℝ := (A.card : ℝ) * (B.card : ℝ) with hudef
  have ha : (0 : ℝ) < A.card := by exact_mod_cast Finset.card_pos.mpr hA
  have hb : (0 : ℝ) < B.card := by exact_mod_cast Finset.card_pos.mpr hB
  have hu : 0 < u := mul_pos ha hb
  have hq : (2 : ℝ) ≤ q := by
    have h : 1 < Fintype.card F := Fintype.one_lt_card
    rw [hqdef]
    exact_mod_cast h
  set M : ℝ := min (u / 2) (q / 10) with hMdef
  have hM : 0 < M := lt_min (by linarith) (by linarith)
  have hM1 : M ≤ u / 2 := min_le_left _ _
  have hM2 : M ≤ q / 10 := min_le_right _ _
  have hsmall : ∀ ξ : F, ξ ≠ 0 →
      ((auditAdd A (auditDilate B ξ)).card : ℝ) < M := by
    intro ξ hξ
    have h := hcon ξ hξ
    rw [hMdef, hudef, hqdef]
    exact h
  set r : F → F → ℝ := fun ξ z =>
    ∑ p ∈ A.product B, if p.1 + ξ * p.2 = z then 1 else 0 with hrdef
  set E : F → ℝ := fun ξ => ∑ z : F, r ξ z ^ 2 with hEdef
  have hr_nonneg : ∀ ξ z, 0 ≤ r ξ z := by
    intro ξ z
    apply Finset.sum_nonneg
    intro p _
    split_ifs <;> norm_num
  have hsum_r : ∀ ξ, ∑ z : F, r ξ z = u := by
    intro ξ
    rw [hudef]
    simp only [hrdef]
    rw [Finset.sum_comm]
    simp [Finset.sum_ite_eq', Finset.card_product]
  have hE_eq : ∀ ξ, E ξ =
      ∑ p ∈ A.product B, ∑ p' ∈ A.product B,
        if p.1 + ξ * p.2 = p'.1 + ξ * p'.2 then 1 else 0 := by
    intro ξ
    rw [hEdef]
    simp only []
    have step1 : ∀ z : F, r ξ z ^ 2 =
        ∑ p ∈ A.product B, ∑ p' ∈ A.product B,
          (if p.1 + ξ * p.2 = z then 1 else 0) *
          (if p'.1 + ξ * p'.2 = z then 1 else 0) := by
      intro z
      rw [sq, hrdef]
      simp only []
      rw [Finset.sum_mul_sum]
    rw [Finset.sum_congr rfl (fun z _ => step1 z)]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro p _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro p' _
    by_cases he : p.1 + ξ * p.2 = p'.1 + ξ * p'.2
    · rw [if_pos he]
      have : ∀ z : F, (if p.1 + ξ * p.2 = z then (1 : ℝ) else 0) *
            (if p'.1 + ξ * p'.2 = z then 1 else 0) =
          if p.1 + ξ * p.2 = z then 1 else 0 := by
        intro z
        by_cases hz : p.1 + ξ * p.2 = z
        · rw [if_pos hz, if_pos (he.symm.trans hz)]; norm_num
        · rw [if_neg hz]; norm_num
      rw [Finset.sum_congr rfl (fun z _ => this z)]
      simp [Finset.sum_ite_eq']
    · rw [if_neg he]
      apply Finset.sum_eq_zero
      intro z _
      by_cases hz : p.1 + ξ * p.2 = z
      · have hz' : ¬ p'.1 + ξ * p'.2 = z := by
          intro h'; exact he (hz.trans h'.symm)
        rw [if_pos hz, if_neg hz']; norm_num
      · rw [if_neg hz]; norm_num
  have hE_pos : ∀ ξ, 0 < E ξ := by
    intro ξ
    by_contra hle
    push_neg at hle
    have hE0 : E ξ = 0 := le_antisymm hle (by
      rw [hEdef]; exact Finset.sum_nonneg (fun z _ => sq_nonneg _))
    have hr0 : ∀ z, r ξ z = 0 := by
      intro z
      have h := (Finset.sum_eq_zero_iff_of_nonneg
        (s := Finset.univ) (f := fun z => r ξ z ^ 2)
        (fun z _ => sq_nonneg _)).mp hE0 z (Finset.mem_univ z)
      exact (pow_eq_zero_iff (by norm_num : (2 : ℕ) ≠ 0)).mp h
    have hsum0 : ∑ z : F, r ξ z = 0 :=
      Finset.sum_eq_zero (fun z _ => hr0 z)
    rw [hsum_r ξ] at hsum0
    exact hu.ne' hsum0
  have hcauchy : ∀ ξ, u ^ 2 ≤
      ((auditAdd A (auditDilate B ξ)).card : ℝ) * E ξ := by
    intro ξ
    set S := auditAdd A (auditDilate B ξ) with hSdef
    have hr_out : ∀ z ∉ S, r ξ z = 0 := by
      intro z hz
      rw [hrdef]
      simp only []
      apply Finset.sum_eq_zero
      intro p hp
      obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
      by_cases he : p.1 + ξ * p.2 = z
      · exfalso
        apply hz
        rw [hSdef]
        simp only [auditAdd, auditDilate]
        apply Finset.mem_image.mpr
        refine ⟨(p.1, ξ * p.2), ?_, ?_⟩
        · exact Finset.mem_product.mpr
            ⟨hp1, Finset.mem_image.mpr ⟨p.2, hp2, rfl⟩⟩
        · exact he
      · rw [if_neg he]
    have hsumS : ∑ z ∈ S, r ξ z = u := by
      rw [← hsum_r ξ]
      exact Finset.sum_subset (Finset.subset_univ S)
        (fun z _ hz => hr_out z hz)
    have hES : ∑ z ∈ S, r ξ z ^ 2 = E ξ := by
      rw [hEdef]
      exact Finset.sum_subset (Finset.subset_univ S)
        (fun z _ hz => by rw [hr_out z hz]; norm_num)
    have h := Finset.sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℝ)) (fun z => r ξ z)
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at h
    rw [hsumS, hES] at h
    exact h
  have hsumE : ∑ ξ ∈ Finset.univ.erase (0 : F), E ξ ≤
      (q - 1) * u + u ^ 2 := by
    have hswap : ∑ ξ ∈ Finset.univ.erase (0 : F), E ξ =
        ∑ p ∈ A.product B, ∑ p' ∈ A.product B,
          ∑ ξ ∈ Finset.univ.erase (0 : F),
            if p.1 + ξ * p.2 = p'.1 + ξ * p'.2 then (1 : ℝ) else 0 := by
      rw [Finset.sum_congr rfl (fun ξ _ => hE_eq ξ), Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro p _
      rw [Finset.sum_comm]
    rw [hswap]
    have hinner : ∀ p ∈ A.product B, ∀ p' ∈ A.product B,
        (∑ ξ ∈ Finset.univ.erase (0 : F),
          if p.1 + ξ * p.2 = p'.1 + ξ * p'.2 then (1 : ℝ) else 0) ≤
        if p = p' then q - 1 else 1 := by
      intro p _ p' _
      rw [← Finset.sum_filter]
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
      by_cases hpp : p = p'
      · rw [if_pos hpp]
        have hcard : ((Finset.univ.erase (0 : F)).filter
            (fun ξ => p.1 + ξ * p.2 = p'.1 + ξ * p'.2)).card ≤
            (Finset.univ.erase (0 : F)).card :=
          Finset.card_filter_le _ _
        rw [Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ] at hcard
        have hcast : (((Finset.univ.erase (0 : F)).filter
            (fun ξ => p.1 + ξ * p.2 = p'.1 + ξ * p'.2)).card : ℝ) ≤
            ((Fintype.card F - 1 : ℕ) : ℝ) := by exact_mod_cast hcard
        have hq1 : (1 : ℝ) ≤ q := by linarith
        rw [hqdef]
        have : ((Fintype.card F - 1 : ℕ) : ℝ) = (Fintype.card F : ℝ) - 1 := by
          rw [Nat.cast_sub Fintype.card_pos]; simp
        linarith [hcast, this.le]
      · rw [if_neg hpp]
        have hsub : ((Finset.univ.erase (0 : F)).filter
            (fun ξ => p.1 + ξ * p.2 = p'.1 + ξ * p'.2)).card ≤ 1 := by
          rw [Finset.card_le_one]
          intro ξ hξ η hη
          rw [Finset.mem_filter] at hξ hη
          by_cases hbb : p.2 = p'.2
          · exfalso
            apply hpp
            have haa : p.1 = p'.1 := by
              have h := hξ.2
              rw [hbb] at h
              exact add_right_cancel h
            exact Prod.ext haa hbb
          · have h1 : ξ * (p.2 - p'.2) = p'.1 - p.1 := by
              have h := hξ.2
              linear_combination h
            have h2 : η * (p.2 - p'.2) = p'.1 - p.1 := by
              have h := hη.2
              linear_combination h
            have h3 : ξ * (p.2 - p'.2) = η * (p.2 - p'.2) := by rw [h1, h2]
            exact mul_right_cancel₀ (sub_ne_zero.mpr hbb) h3
        exact_mod_cast hsub
    calc (∑ p ∈ A.product B, ∑ p' ∈ A.product B,
            ∑ ξ ∈ Finset.univ.erase (0 : F),
              if p.1 + ξ * p.2 = p'.1 + ξ * p'.2 then (1 : ℝ) else 0)
        ≤ (∑ p ∈ A.product B, ∑ p' ∈ A.product B,
            if p = p' then q - 1 else 1) :=
          Finset.sum_le_sum (fun p hp => Finset.sum_le_sum (fun p' hp' => hinner p hp p' hp'))
      _ ≤ (q - 1) * u + u ^ 2 := by
          have hcard : ((A.product B).card : ℝ) = u := by
            rw [hudef]
            exact_mod_cast Finset.card_product A B
          have hbound : ∀ p ∈ A.product B,
              (∑ p' ∈ A.product B, if p = p' then q - 1 else (1 : ℝ)) ≤
              (q - 1) + u := by
            intro p hp
            have h1 : (∑ p' ∈ A.product B, if p = p' then q - 1 else (1 : ℝ)) =
                (q - 2) + u := by
              have hsplit : ∀ p' ∈ A.product B,
                  (if p = p' then q - 1 else (1 : ℝ)) =
                  1 + if p = p' then q - 2 else 0 := by
                intro p' _
                by_cases h : p = p' <;> simp [h] <;> ring
              rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib,
                Finset.sum_const, nsmul_eq_mul, hcard,
                Finset.sum_ite_eq (A.product B) p (fun _ => q - 2), if_pos hp]
              ring
            rw [h1]; linarith
          calc (∑ p ∈ A.product B, ∑ p' ∈ A.product B,
                  if p = p' then q - 1 else (1 : ℝ))
              ≤ ∑ _p ∈ A.product B, ((q - 1) + u) :=
                Finset.sum_le_sum hbound
            _ = u * ((q - 1) + u) := by
                rw [Finset.sum_const, nsmul_eq_mul, hcard]
            _ = (q - 1) * u + u ^ 2 := by ring
  have hkey : (q - 1) * u ^ 2 < M * ((q - 1) * u + u ^ 2) := by
    have hterm : ∀ ξ ∈ Finset.univ.erase (0 : F), u ^ 2 < M * E ξ := by
      intro ξ hξ
      rw [Finset.mem_erase] at hξ
      calc u ^ 2 ≤ ((auditAdd A (auditDilate B ξ)).card : ℝ) * E ξ := hcauchy ξ
        _ < M * E ξ :=
            mul_lt_mul_of_pos_right (hsmall ξ hξ.1) (hE_pos ξ)
    have hsumlt : ∑ _ξ ∈ Finset.univ.erase (0 : F), u ^ 2 <
        ∑ ξ ∈ Finset.univ.erase (0 : F), M * E ξ := by
      apply Finset.sum_lt_sum
      · intro ξ hξ; exact (hterm ξ hξ).le
      · refine ⟨1, ?_, hterm 1 ?_⟩
        · rw [Finset.mem_erase]
          exact ⟨one_ne_zero, Finset.mem_univ 1⟩
        · rw [Finset.mem_erase]
          exact ⟨one_ne_zero, Finset.mem_univ 1⟩
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ (0 : F)),
      Finset.card_univ, ← Finset.mul_sum] at hsumlt
    have hcast : ((Fintype.card F - 1 : ℕ) : ℝ) = q - 1 := by
      rw [hqdef, Nat.cast_sub Fintype.card_pos]; simp
    rw [hcast] at hsumlt
    calc (q - 1) * u ^ 2 < M * ∑ ξ ∈ Finset.univ.erase (0 : F), E ξ := hsumlt
      _ ≤ M * ((q - 1) * u + u ^ 2) :=
          mul_le_mul_of_nonneg_left hsumE hM.le
  have halg : M * ((q - 1) * u + u ^ 2) ≤ (q - 1) * u ^ 2 := by
    by_cases hcase : u ≤ q - 1
    · have h1 : (q - 1) * u + u ^ 2 ≤ 2 * (q - 1) * u := by
        nlinarith [hu, hq, hcase, mul_le_mul_of_nonneg_left hcase hu.le]
      calc M * ((q - 1) * u + u ^ 2) ≤ (u / 2) * (2 * (q - 1) * u) := by
            apply mul_le_mul hM1 h1 (by nlinarith [hu, hq, mul_pos hu (show (0 : ℝ) < q - 1 by linarith)]) (by linarith [hu])
        _ = (q - 1) * u ^ 2 := by ring
    · push_neg at hcase
      have h1 : q * ((q - 1) * u + u ^ 2) ≤ 10 * ((q - 1) * u ^ 2) := by
        nlinarith [hu, hq, hcase, mul_pos hu (by linarith : (0 : ℝ) < q - 1),
          mul_lt_mul_of_pos_right hcase (show (0 : ℝ) < 9 * q - 10 by linarith)]
      calc M * ((q - 1) * u + u ^ 2) ≤ (q / 10) * ((q - 1) * u + u ^ 2) := by
            apply mul_le_mul_of_nonneg_right hM2 (by nlinarith [hu, hq, mul_pos hu (show (0 : ℝ) < q - 1 by linarith)])
        _ ≤ (q - 1) * u ^ 2 := by linarith [h1]
  exact not_lt.mpr halg hkey

end Sub.S9331
