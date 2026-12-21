import Mathlib
import Audit.A3374

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9340

open Finset
open Audit.A3374

theorem abs_one_aux {x : ℝ} (h : sgEntry x) (hx : x ≠ 0) : |x| = 1 := by
  rcases h with rfl | rfl | rfl
  · exact absurd rfl hx
  · norm_num
  · norm_num

theorem abs_le_one_aux {x : ℝ} (h : sgEntry x) : |x| ≤ 1 := by
  rcases h with rfl | rfl | rfl <;> norm_num

theorem prove_claim_60 : Audit.A3374.claim_60 := by
  intro V E _ _ _ A H ha
  classical
  have hcommon : ∀ {e f : E} {i k : V}, e ≠ f →
      H i e ≠ 0 → H i f ≠ 0 → H k e ≠ 0 → H k f ≠ 0 → i = k := by
    intro e f i k hef hie hif hke hkf
    by_contra hik
    have hpair := (ha.2.2.2 i k hik).1
    have hle : (∑ g ∈ ({e, f} : Finset E), |H i g| * |H k g|) ≤
        ∑ g, |H i g| * |H k g| :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun g _ _ => mul_nonneg (abs_nonneg _) (abs_nonneg _))
    rw [Finset.sum_pair hef, hpair] at hle
    rw [abs_one_aux (ha.2.1 i e) hie, abs_one_aux (ha.2.1 k e) hke,
      abs_one_aux (ha.2.1 i f) hif, abs_one_aux (ha.2.1 k f) hkf] at hle
    have hA : |A i k| ≤ 1 := abs_le_one_aux (ha.1.2.2 i k)
    norm_num at hle
    linarith
  have hline : ∀ {e f : E} {i : V}, e ≠ f → H i e ≠ 0 → H i f ≠ 0 →
      sgLine H e f = -(H i e * H i f) := by
    intro e f i hef hie hif
    have hsum : (∑ k, H k e * H k f) = H i e * H i f := by
      apply Finset.sum_eq_single i
      · intro k _ hki
        by_contra hne
        have hke : H k e ≠ 0 := left_ne_zero_of_mul hne
        have hkf : H k f ≠ 0 := right_ne_zero_of_mul hne
        exact hki (hcommon hef hie hif hke hkf).symm
      · intro hi
        exact absurd (Finset.mem_univ i) hi
    simp [sgLine, hef, hsum]
  have hsupport : ∀ {e : E} {x y k : V}, x ≠ y → H x e ≠ 0 → H y e ≠ 0 →
      H k e ≠ 0 → k = x ∨ k = y := by
    intro e x y k hxy hxe hye hke
    by_contra hnot
    push_neg at hnot
    have hle : (∑ i ∈ ({x, y, k} : Finset V), |H i e|) ≤ ∑ i, |H i e| :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun i _ _ => abs_nonneg _)
    rw [ha.2.2.1 e] at hle
    have hsum3 : (∑ i ∈ ({x, y, k} : Finset V), |H i e|) = 3 := by
      rw [Finset.sum_insert (by simp [hxy, Ne.symm hnot.1]),
        Finset.sum_pair (Ne.symm hnot.2),
        abs_one_aux (ha.2.1 x e) hxe, abs_one_aux (ha.2.1 y e) hye,
        abs_one_aux (ha.2.1 k e) hke]
      norm_num
    rw [hsum3] at hle
    norm_num at hle
  refine ⟨sgLineId A H ha, ?_, ?_, ?_⟩
  · ext e f
    by_cases hef : e = f
    · subst f
      simp [sgU, sgUL, sgLine]
    · by_cases hex : ∃ i, H i e ≠ 0 ∧ H i f ≠ 0
      · obtain ⟨i, hie, hif⟩ := hex
        have hsum : (∑ k, |H k e| * |H k f|) = |H i e| * |H i f| := by
          apply Finset.sum_eq_single i
          · intro k _ hki
            by_contra hne
            have hke : H k e ≠ 0 := by
              intro hz
              apply hne
              rw [hz]
              simp
            have hkf : H k f ≠ 0 := by
              intro hz
              apply hne
              rw [hz]
              simp
            exact hki (hcommon hef hie hif hke hkf).symm
          · intro hi
            exact absurd (Finset.mem_univ i) hi
        simp only [sgU, sgUL, Matrix.of_apply, if_neg hef, hline hef hie hif, hsum,
          abs_neg, abs_mul]
      · push_neg at hex
        have h1 : (∑ k, H k e * H k f) = 0 := by
          apply Finset.sum_eq_zero
          intro k _
          by_cases hke : H k e = 0
          · rw [hke, zero_mul]
          · rw [hex k hke, mul_zero]
        have h2 : (∑ k, |H k e| * |H k f|) = 0 := by
          apply Finset.sum_eq_zero
          intro k _
          by_cases hke : H k e = 0
          · rw [hke]
            simp
          · rw [hex k hke]
            simp
        simp only [sgU, sgUL, sgLine, Matrix.of_apply, if_neg hef, h1, h2, neg_zero,
          abs_zero]
  · intro n v hcyc e he hedge
    obtain ⟨hn3, hvn, hinj, hadj⟩ := hcyc
    have hvne : ∀ j, j < n → v j ≠ v (j + 1) := by
      intro j hj hEq
      have h := hadj j hj
      rw [← hEq, ha.1.1] at h
      exact h rfl
    have hveq : ∀ {a b : ℕ}, a < n → b ≤ n → v a = v b →
        a = b ∨ (a = 0 ∧ b = n) := by
      intro a b ha hb hEq
      by_cases hbn : b < n
      · left
        exact hinj (Set.mem_Iio.mpr ha) (Set.mem_Iio.mpr hbn) hEq
      · right
        have hbn' : b = n := by omega
        subst hbn'
        refine ⟨?_, rfl⟩
        have h0 : v a = v 0 := by rw [hEq, hvn]
        exact hinj (Set.mem_Iio.mpr ha) (Set.mem_Iio.mpr (by omega)) h0
    have heinj_key : ∀ {a b : ℕ}, a < b → b < n → e a = e b → False := by
      intro a b hlt hb hab
      have ha : a < n := by omega
      have hsupp : v b = v a ∨ v b = v (a + 1) := by
        apply hsupport (hvne a ha) (hedge a ha).1 (hedge a ha).2
        rw [hab]
        exact (hedge b hb).1
      rcases hsupp with hba | hba
      · have hEq : b = a :=
          hinj (Set.mem_Iio.mpr hb) (Set.mem_Iio.mpr ha) hba
        omega
      · have hb_eq : b = a + 1 := by
          rcases hveq hb (by omega) hba with h | ⟨h0, -⟩
          · exact h
          · omega
        have hsupp2 : v (b + 1) = v a ∨ v (b + 1) = v (a + 1) := by
          apply hsupport (hvne a ha) (hedge a ha).1 (hedge a ha).2
          rw [hab]
          exact (hedge b hb).2
        rcases hsupp2 with h2 | h2
        · rcases hveq ha (by omega) h2.symm with h | ⟨ha0, hb1⟩
          · omega
          · omega
        · rw [← hb_eq] at h2
          exact hvne b hb h2.symm
    have heinj : Set.InjOn e (Set.Iio n) := by
      intro a ha b hb hab
      simp only [Set.mem_Iio] at ha hb
      rcases lt_trichotomy a b with hlt | hEq | hgt
      · exact absurd (heinj_key hlt hb hab) (by simp)
      · exact hEq
      · exact absurd (heinj_key hgt ha hab.symm) (by simp)
    have hcommon_vertex : ∀ j, j < n →
        H (v (j + 1)) (e j) ≠ 0 ∧ H (v (j + 1)) (e (j + 1)) ≠ 0 := by
      intro j hj
      refine ⟨(hedge j hj).2, ?_⟩
      by_cases hj1 : j + 1 < n
      · exact (hedge (j + 1) hj1).1
      · have hjn : j + 1 = n := by omega
        rw [hjn, he, hvn]
        exact (hedge 0 (by omega)).1
    have hene : ∀ j, j < n → e j ≠ e (j + 1) := by
      intro j hj hEq
      by_cases hj1 : j + 1 < n
      · have hsupp : v (j + 2) = v j ∨ v (j + 2) = v (j + 1) := by
          apply hsupport (hvne j hj) (hedge j hj).1 (hedge j hj).2
          rw [hEq]
          have h := (hedge (j + 1) hj1).2
          rwa [show j + 1 + 1 = j + 2 by ring] at h
        rcases hsupp with h2 | h2
        · rcases hveq hj (by omega) h2.symm with h | ⟨hj0, hjn2⟩
          · omega
          · omega
        · have h2' : v (j + 1) = v (j + 1 + 1) := by
            rw [show j + 1 + 1 = j + 2 by ring]
            exact h2.symm
          exact hvne (j + 1) hj1 h2'
      · have hjn : j + 1 = n := by omega
        have hsupp : v 1 = v j ∨ v 1 = v (j + 1) := by
          apply hsupport (hvne j hj) (hedge j hj).1 (hedge j hj).2
          rw [hEq, hjn, he]
          exact (hedge 0 (by omega)).2
        rcases hsupp with h2 | h2
        · have : 1 = j :=
            hinj (Set.mem_Iio.mpr (by omega)) (Set.mem_Iio.mpr hj) h2
          omega
        · rw [hjn, hvn] at h2
          have : 1 = 0 :=
            hinj (Set.mem_Iio.mpr (by omega)) (Set.mem_Iio.mpr (by omega)) h2
          omega
    have hfactor : ∀ j, j < n →
        sgLine H (e j) (e (j + 1)) =
          -(H (v (j + 1)) (e j) * H (v (j + 1)) (e (j + 1))) :=
      fun j hj => hline (hene j hj) (hcommon_vertex j hj).1
        (hcommon_vertex j hj).2
    refine ⟨⟨hn3, he, heinj, fun j hj => ?_⟩, ?_⟩
    · rw [hfactor j hj]
      exact neg_ne_zero.mpr (mul_ne_zero (hcommon_vertex j hj).1
        (hcommon_vertex j hj).2)
    · have hx : ∀ j, j < n →
          H (v j) (e j) * H (v (j + 1)) (e j) = -A (v j) (v (j + 1)) := by
        intro j hj
        exact (ha.2.2.2 (v j) (v (j + 1)) (hvne j hj)).2 (e j)
          (hedge j hj).1 (hedge j hj).2
      have hprod_line : sgProd (sgLine H) n e =
          ∏ j ∈ Finset.range n,
            (-(H (v (j + 1)) (e j) * H (v (j + 1)) (e (j + 1)))) := by
        unfold sgProd
        apply Finset.prod_congr rfl
        intro j hj
        exact hfactor j (Finset.mem_range.mp hj)
      have hshift : (∏ j ∈ Finset.range n, H (v (j + 1)) (e (j + 1))) =
          ∏ j ∈ Finset.range n, H (v j) (e j) := by
        have h1 := Finset.prod_range_succ (fun j => H (v j) (e j)) n
        have h2 := Finset.prod_range_succ' (fun j => H (v j) (e j)) n
        have hnn : H (v n) (e n) = H (v 0) (e 0) := by rw [he, hvn]
        rw [hnn] at h1
        have hne0 : H (v 0) (e 0) ≠ 0 := (hedge 0 (by omega)).1
        have heq : (∏ j ∈ Finset.range n, H (v j) (e j)) * H (v 0) (e 0) =
            (∏ j ∈ Finset.range n, H (v (j + 1)) (e (j + 1))) *
              H (v 0) (e 0) := by
          calc
            _ = ∏ j ∈ Finset.range (n + 1), H (v j) (e j) := h1.symm
            _ = (∏ j ∈ Finset.range n, H (v (j + 1)) (e (j + 1))) *
                H (v 0) (e 0) := h2
        exact (mul_right_cancel₀ hne0 heq).symm
      calc
        sgProd (sgLine H) n e =
            (-1) ^ n * ((∏ j ∈ Finset.range n, H (v (j + 1)) (e j)) *
              ∏ j ∈ Finset.range n, H (v j) (e j)) := by
          rw [hprod_line, Finset.prod_neg, Finset.card_range,
            Finset.prod_mul_distrib, hshift]
        _ = (-1) ^ n * ∏ j ∈ Finset.range n,
              (H (v j) (e j) * H (v (j + 1)) (e j)) := by
          rw [Finset.prod_mul_distrib]
          ring
        _ = ∏ j ∈ Finset.range n, A (v j) (v (j + 1)) := by
          symm
          calc
            ∏ j ∈ Finset.range n, A (v j) (v (j + 1)) =
                ∏ j ∈ Finset.range n,
                  (-(H (v j) (e j) * H (v (j + 1)) (e j))) := by
              apply Finset.prod_congr rfl
              intro j hj
              rw [hx j (Finset.mem_range.mp hj)]
              ring
            _ = (-1) ^ n * ∏ j ∈ Finset.range n,
                  (H (v j) (e j) * H (v (j + 1)) (e j)) := by
              rw [Finset.prod_neg, Finset.card_range]
        _ = sgProd A n v := rfl
  · intro i e f g hef hfg hge hie hif hig
    rw [hline hef hie hif, hline hfg hif hig,
      hline hge hig hie]
    have hsq : ∀ x : ℝ, sgEntry x → x ≠ 0 → x * x = 1 := by
      intro x hx hx0
      rw [(sgAbs hx).1, abs_one_aux hx hx0]
    have he2 := hsq _ (ha.2.1 i e) hie
    have hf2 := hsq _ (ha.2.1 i f) hif
    have hg2 := hsq _ (ha.2.1 i g) hig
    have hprod : (-(H i e * H i f)) * (-(H i f * H i g)) *
        (-(H i g * H i e)) =
        -((H i e * H i e) * (H i f * H i f) * (H i g * H i g)) := by ring
    rw [hprod, he2, hf2, hg2]
    norm_num

end Sub.S9340
