import Mathlib
import Audit.A3591

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9377

open Audit.A3591
open Matrix Finset

theorem entry_abs_le {x : ℝ} (h : sgEntry x) : |x| ≤ 1 := by
  rcases h with rfl | rfl | rfl <;> norm_num

theorem entry_abs_eq {x : ℝ} (h : sgEntry x) : |x| = 0 ∨ |x| = 1 := by
  rcases h with rfl | rfl | rfl <;> norm_num

theorem abs_one {x : ℝ} (h : sgEntry x) (hx : x ≠ 0) : |x| = 1 := by
  rcases entry_abs_eq h with h | h
  · exact absurd (abs_eq_zero.mp h) hx
  · exact h

theorem common_abs {V E : Type} [Fintype V] [Fintype E] {A : SgM V}
    {H : Matrix V E ℝ} (hinc : sgInc A H) {e g : E} (heg : e ≠ g) :
    |∑ i, H i e * H i g| = ∑ i, |H i e| * |H i g| := by
  classical
  by_cases hex : ∃ i, H i e ≠ 0 ∧ H i g ≠ 0
  · obtain ⟨i0, he0, hg0⟩ := hex
    have huniq : ∀ i, i ≠ i0 → H i e = 0 ∨ H i g = 0 := by
      intro i hi
      by_contra hcon
      push_neg at hcon
      have hsum := (hinc.2.2.2 i i0 hi).1
      have hle : |A i i0| ≤ 1 := entry_abs_le (hinc.1.2.2 i i0)
      have ht : ∀ x : E, x = e ∨ x = g → |H i x| * |H i0 x| = 1 := by
        intro x hx
        rcases hx with rfl | rfl
        · rw [abs_one (hinc.2.1 i x) hcon.1, abs_one (hinc.2.1 i0 x) he0, mul_one]
        · rw [abs_one (hinc.2.1 i x) hcon.2, abs_one (hinc.2.1 i0 x) hg0, mul_one]
      have hge : (2 : ℝ) ≤ ∑ x, |H i x| * |H i0 x| := by
        have h1 := Finset.add_sum_erase Finset.univ
          (fun x => |H i x| * |H i0 x|) (Finset.mem_univ e)
        have h2 : |H i g| * |H i0 g| ≤
            ∑ x ∈ Finset.univ.erase e, |H i x| * |H i0 x| :=
          Finset.single_le_sum (f := fun x => |H i x| * |H i0 x|)
            (fun x _ => mul_nonneg (abs_nonneg _) (abs_nonneg _))
            (Finset.mem_erase.mpr ⟨Ne.symm heg, Finset.mem_univ g⟩)
        rw [ht e (Or.inl rfl)] at h1
        rw [ht g (Or.inr rfl)] at h2
        linarith
      rw [hsum] at hge
      linarith
    have hL : (∑ i, H i e * H i g) = H i0 e * H i0 g :=
      Finset.sum_eq_single i0
        (fun i _ hi => by rcases huniq i hi with h | h <;> simp [h])
        (fun h => absurd (Finset.mem_univ i0) h)
    have hR : (∑ i, |H i e| * |H i g|) = |H i0 e| * |H i0 g| :=
      Finset.sum_eq_single i0
        (fun i _ hi => by rcases huniq i hi with h | h <;> simp [h])
        (fun h => absurd (Finset.mem_univ i0) h)
    rw [hL, hR, abs_mul]
  · push_neg at hex
    have hz : ∀ i : V, H i e * H i g = 0 ∧ |H i e| * |H i g| = 0 := by
      intro i
      by_cases h : H i e = 0
      · simp [h]
      · have hg : H i g = 0 := hex i h
        simp [hg]
    rw [Finset.sum_eq_zero (fun i _ => (hz i).1),
      Finset.sum_eq_zero (fun i _ => (hz i).2)]
    simp


theorem support_unique {V E : Type} [Fintype V] [Fintype E] {A : SgM V}
    {H : Matrix V E ℝ} (hinc : sgInc A H) {e : E} {i j k : V}
    (hij : i ≠ j) (hi : H i e ≠ 0) (hj : H j e ≠ 0) (hk : H k e ≠ 0) :
    k = i ∨ k = j := by
  classical
  by_contra hcon
  push_neg at hcon
  have hsum : (∑ x ∈ ({i, j, k} : Finset V), |H x e|) ≤ ∑ x, |H x e| :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun x _ _ => abs_nonneg _)
  rw [hinc.2.2.1 e] at hsum
  have hcard : ({i, j, k} : Finset V).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_singleton]
    · simp [Ne.symm hcon.2]
    · simp [hij, Ne.symm hcon.1]
  have hterms : (∑ x ∈ ({i, j, k} : Finset V), |H x e|) = 3 := by
    rw [Finset.sum_insert (by simp [hij, Ne.symm hcon.1]),
      Finset.sum_insert (by simp [Ne.symm hcon.2]), Finset.sum_singleton,
      abs_one (hinc.2.1 i e) hi, abs_one (hinc.2.1 j e) hj,
      abs_one (hinc.2.1 k e) hk]
    norm_num
  rw [hterms] at hsum
  norm_num at hsum

theorem line_entry {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    {A : SgM V} {H : Matrix V E ℝ} (hinc : sgInc A H) {e f : E} {w : V}
    (hef : e ≠ f) (he : H w e ≠ 0) (hf : H w f ≠ 0) :
    sgLine H e f = -(H w e * H w f) := by
  classical
  have huniq : ∀ i, i ≠ w → H i e = 0 ∨ H i f = 0 := by
    intro i hi
    by_contra hcon
    push_neg at hcon
    have hsum := (hinc.2.2.2 i w hi).1
    have hle : |A i w| ≤ 1 := entry_abs_le (hinc.1.2.2 i w)
    have ht : ∀ x : E, x = e ∨ x = f → |H i x| * |H w x| = 1 := by
      intro x hx
      rcases hx with rfl | rfl
      · rw [abs_one (hinc.2.1 i x) hcon.1, abs_one (hinc.2.1 w x) he, mul_one]
      · rw [abs_one (hinc.2.1 i x) hcon.2, abs_one (hinc.2.1 w x) hf, mul_one]
    have hge : (2 : ℝ) ≤ ∑ x, |H i x| * |H w x| := by
      have h1 := Finset.add_sum_erase Finset.univ
        (fun x => |H i x| * |H w x|) (Finset.mem_univ e)
      have h2 : |H i f| * |H w f| ≤
          ∑ x ∈ Finset.univ.erase e, |H i x| * |H w x| :=
        Finset.single_le_sum (f := fun x => |H i x| * |H w x|)
          (fun x _ => mul_nonneg (abs_nonneg _) (abs_nonneg _))
          (Finset.mem_erase.mpr ⟨Ne.symm hef, Finset.mem_univ f⟩)
      rw [ht e (Or.inl rfl)] at h1
      rw [ht f (Or.inr rfl)] at h2
      linarith
    rw [hsum] at hge
    linarith
  have hsum : (∑ i, H i e * H i f) = H w e * H w f :=
    Finset.sum_eq_single w
      (fun i _ hi => by rcases huniq i hi with h | h <;> simp [h])
      (fun h => absurd (Finset.mem_univ w) h)
  unfold sgLine
  simp only [Matrix.of_apply, if_neg hef]
  rw [hsum]

theorem prove_claim_60 : Audit.A3591.claim_60 := by
  intro V E _ _ _ A H hinc
  classical
  refine ⟨sgLineId A H hinc, ?_, ?_, ?_⟩
  · ext e f
    by_cases hef : e = f
    · subst hef
      simp [sgU, sgLine, sgUL]
    · simp only [sgU, Matrix.of_apply, sgLine, if_neg hef, sgUL]
      rw [abs_neg, common_abs hinc hef]
  · intro n v hc e hen he
    obtain ⟨hn3, hvn, hvinj, hvedge⟩ := hc
    have hvv : ∀ j < n, v j ≠ v (j + 1) := by
      intro j hj hEq
      by_cases hj1 : j + 1 < n
      · have := hvinj (Set.mem_Iio.mpr hj) (Set.mem_Iio.mpr hj1) hEq
        omega
      · have hjn : j + 1 = n := by omega
        rw [hjn, hvn] at hEq
        have := hvinj (Set.mem_Iio.mpr hj) (Set.mem_Iio.mpr (by omega : 0 < n)) hEq
        omega
    have he_ne : ∀ j < n, e j ≠ e (j + 1) := by
      intro j hj hEq
      by_cases hj1 : j + 1 < n
      · have hsupp := support_unique hinc (hvv j hj) (he j hj).1 (he j hj).2
          (show H (v (j + 1 + 1)) (e j) ≠ 0 from hEq ▸ (he (j + 1) hj1).2)
        rcases hsupp with h | h
        · by_cases hj2 : j + 1 + 1 < n
          · have := hvinj (Set.mem_Iio.mpr hj2) (Set.mem_Iio.mpr hj) h
            omega
          · have hjn : j + 1 + 1 = n := by omega
            rw [hjn, hvn] at h
            have := hvinj (Set.mem_Iio.mpr (by omega : 0 < n))
              (Set.mem_Iio.mpr hj) h
            omega
        · by_cases hj2 : j + 1 + 1 < n
          · have := hvinj (Set.mem_Iio.mpr hj2) (Set.mem_Iio.mpr hj1) h
            omega
          · have hjn : j + 1 + 1 = n := by omega
            rw [hjn, hvn] at h
            have := hvinj (Set.mem_Iio.mpr (by omega : 0 < n))
              (Set.mem_Iio.mpr hj1) h
            omega
      · have hjn : j + 1 = n := by omega
        have hsupp := support_unique hinc (hvv j hj) (he j hj).1 (he j hj).2
          (show H (v 1) (e j) ≠ 0 from by
            have h1 : e (j + 1) = e 0 := by rw [hjn]; exact hen
            rw [hEq, h1]
            exact (he 0 (by omega)).2)
        rcases hsupp with h | h
        · have := hvinj (Set.mem_Iio.mpr (by omega : 1 < n))
            (Set.mem_Iio.mpr hj) h
          omega
        · rw [hjn, hvn] at h
          have := hvinj (Set.mem_Iio.mpr (by omega : 1 < n))
            (Set.mem_Iio.mpr (by omega : 0 < n)) h
          omega
    have he_key : ∀ i j : ℕ, i < j → j < n → e i ≠ e j := by
      intro i j hij hj hEq
      have hi : i < n := lt_trans hij hj
      by_cases hj1 : j + 1 < n
      · have hsupp := support_unique hinc (hvv j hj) (he j hj).1 (he j hj).2
          (show H (v i) (e j) ≠ 0 from hEq ▸ (he i hi).1)
        rcases hsupp with h | h
        · have := hvinj (Set.mem_Iio.mpr hi) (Set.mem_Iio.mpr hj) h
          omega
        · have := hvinj (Set.mem_Iio.mpr hi) (Set.mem_Iio.mpr hj1) h
          omega
      · have hjn : j + 1 = n := by omega
        have hsupp := support_unique hinc (hvv j hj) (he j hj).1 (he j hj).2
          (show H (v i) (e j) ≠ 0 from hEq ▸ (he i hi).1)
        rcases hsupp with h | h
        · have := hvinj (Set.mem_Iio.mpr hi) (Set.mem_Iio.mpr hj) h
          omega
        · rw [hjn, hvn] at h
          have hi0 : i = 0 :=
            hvinj (Set.mem_Iio.mpr hi) (Set.mem_Iio.mpr (by omega : 0 < n)) h
          subst hi0
          have hsupp2 := support_unique hinc (hvv j hj) (he j hj).1 (he j hj).2
            (show H (v 1) (e j) ≠ 0 from hEq ▸ (he 0 (by omega)).2)
          rcases hsupp2 with h2 | h2
          · have := hvinj (Set.mem_Iio.mpr (by omega : 1 < n))
              (Set.mem_Iio.mpr hj) h2
            omega
          · rw [hjn, hvn] at h2
            have := hvinj (Set.mem_Iio.mpr (by omega : 1 < n))
              (Set.mem_Iio.mpr (by omega : 0 < n)) h2
            omega
    have he_inj : Set.InjOn e (Set.Iio n) := by
      intro i hi j hj hEq
      simp only [Set.mem_Iio] at hi hj
      by_contra hne
      rcases lt_or_gt_of_ne hne with h | h
      · exact he_key i j h hj hEq
      · exact he_key j i h hi hEq.symm
    have hline : ∀ j < n, sgLine H (e j) (e (j + 1)) =
        -(H (v (j + 1)) (e j) * H (v (j + 1)) (e (j + 1))) := by
      intro j hj
      by_cases hj1 : j + 1 < n
      · exact line_entry hinc (he_ne j hj) (he j hj).2 (he (j + 1) hj1).1
      · have hjn : j + 1 = n := by omega
        have h1 : e (j + 1) = e 0 := by rw [hjn]; exact hen
        have h2 : v (j + 1) = v 0 := by rw [hjn]; exact hvn
        rw [h1, h2]
        exact line_entry hinc (by rw [← h1]; exact he_ne j hj)
          (by rw [← h2]; exact (he j hj).2) (he 0 (by omega)).1
    refine ⟨⟨hn3, hen, he_inj, fun j hj => ?_⟩, ?_⟩
    · rw [hline j hj]
      exact neg_ne_zero.mpr (mul_ne_zero (he j hj).2 (by
        by_cases hj1 : j + 1 < n
        · exact (he (j + 1) hj1).1
        · have hjn : j + 1 = n := by omega
          have h1 : e (j + 1) = e 0 := by rw [hjn]; exact hen
          have h2 : v (j + 1) = v 0 := by rw [hjn]; exact hvn
          rw [h1, h2]
          exact (he 0 (by omega)).1))
    · unfold sgProd
      rw [Finset.prod_congr rfl (fun j hj => hline j (Finset.mem_range.mp hj))]
      rw [Finset.prod_neg]
      have hreindex : (∏ j ∈ Finset.range n,
            H (v (j + 1)) (e j) * H (v (j + 1)) (e (j + 1))) =
          ∏ j ∈ Finset.range n, H (v j) (e j) * H (v (j + 1)) (e j) := by
        rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
        have hshift : (∏ j ∈ Finset.range n, H (v (j + 1)) (e (j + 1))) =
            ∏ j ∈ Finset.range n, H (v j) (e j) := by
          have h1 := Finset.prod_range_succ' (fun j => H (v j) (e j)) n
          have h2 := Finset.prod_range_succ (fun j => H (v j) (e j)) n
          rw [hen, hvn] at h2
          exact mul_right_cancel₀ (he 0 (by omega)).1 (h1.symm.trans h2)
        rw [hshift, mul_comm]
      rw [hreindex]
      have hpair : ∀ j ∈ Finset.range n,
          H (v j) (e j) * H (v (j + 1)) (e j) = -A (v j) (v (j + 1)) := by
        intro j hj
        exact (hinc.2.2.2 (v j) (v (j + 1)) (hvv j (Finset.mem_range.mp hj))).2
          (e j) (he j (Finset.mem_range.mp hj)).1 (he j (Finset.mem_range.mp hj)).2
      rw [Finset.prod_congr rfl hpair, Finset.prod_neg]
      have hcard : (Finset.range n).card = n := Finset.card_range n
      rw [hcard]
      have hsign : ((-1 : ℝ) ^ n) * ((-1 : ℝ) ^ n) = 1 := by
        rw [← pow_add]
        exact Even.neg_one_pow ⟨n, by ring⟩
      calc (-1 : ℝ) ^ n * ((-1 : ℝ) ^ n * ∏ j ∈ Finset.range n, A (v j) (v (j + 1)))
          = ((-1 : ℝ) ^ n * (-1 : ℝ) ^ n) *
            ∏ j ∈ Finset.range n, A (v j) (v (j + 1)) := by ring
        _ = ∏ j ∈ Finset.range n, A (v j) (v (j + 1)) := by rw [hsign, one_mul]
  · intro i e f g hef hfg hge he hf hg
    rw [line_entry hinc hef he hf, line_entry hinc hfg hf hg,
      line_entry hinc hge hg he]
    have h1 : H i e * H i e = 1 := by
      rcases hinc.2.1 i e with h | h | h
      · exact absurd h he
      · simp [h]
      · simp [h]
    have h2 : H i f * H i f = 1 := by
      rcases hinc.2.1 i f with h | h | h
      · exact absurd h hf
      · simp [h]
      · simp [h]
    have h3 : H i g * H i g = 1 := by
      rcases hinc.2.1 i g with h | h | h
      · exact absurd h hg
      · simp [h]
      · simp [h]
    have : (-(H i e * H i f)) * (-(H i f * H i g)) * (-(H i g * H i e)) =
        -((H i e * H i e) * (H i f * H i f) * (H i g * H i g)) := by ring
    rw [this, h1, h2, h3]
    norm_num

end Sub.S9377
