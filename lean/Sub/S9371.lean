import Mathlib
import Audit.A7572

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9371

open Audit.A7572

lemma realPt_inj {n : ℕ} : Function.Injective (realPt (n := n)) := by
  intro x y h
  funext i
  have h1 := congrFun h i
  unfold realPt at h1
  exact_mod_cast h1

lemma hull_weights {n : ℕ} {X : Finset (ZPoint n)} {z : ZPoint n}
    (hz : inHull X z) :
    ∃ w : ZPoint n → ℝ, (∀ x ∈ X, 0 ≤ w x) ∧ (∑ x ∈ X, w x = 1) ∧
      (∑ x ∈ X, w x • realPt x = realPt z) := by
  unfold inHull at hz
  rw [← Finset.coe_image] at hz
  rw [Finset.mem_convexHull] at hz
  obtain ⟨w, hw0, hw1, hcm⟩ := hz
  have hinj : ∀ x ∈ X, ∀ y ∈ X, realPt x = realPt y → x = y :=
    fun x _ y _ h => realPt_inj h
  refine ⟨fun x => w (realPt x),
    fun x hx => hw0 _ (Finset.mem_image.mpr ⟨x, hx, rfl⟩), ?_, ?_⟩
  · rw [← Finset.sum_image hinj]
    exact hw1
  · have hcm2 : (X.image realPt).centerMass w id =
        ∑ p ∈ X.image realPt, w p • p := by
      unfold Finset.centerMass
      rw [hw1]
      simp
    rw [hcm2, Finset.sum_image hinj] at hcm
    exact hcm

lemma apply_hull_lt {n : ℕ} {X : Finset (ZPoint n)} {a z : ZPoint n}
    {f : LinearRow n} (ha : a ∈ X)
    (hf : ∀ y ∈ X, y ≠ a → f (realPt y) < f (realPt a))
    (hz : inHull X z) (hza : z ≠ a) :
    f (realPt z) < f (realPt a) := by
  obtain ⟨w, hw0, hw1, hwsum⟩ := hull_weights hz
  have hfeval : f (realPt z) = ∑ x ∈ X, w x * f (realPt x) := by
    rw [← hwsum]
    simp [map_sum, map_smul, smul_eq_mul]
  by_contra hnot
  push_neg at hnot
  have hterm : ∀ x ∈ X, 0 ≤ w x * (f (realPt a) - f (realPt x)) := by
    intro x hx
    apply mul_nonneg (hw0 x hx)
    by_cases hxa : x = a
    · subst hxa
      simp
    · have h1 := hf x hx hxa
      linarith
  have hsum : (∑ x ∈ X, w x * (f (realPt a) - f (realPt x))) =
      f (realPt a) - f (realPt z) := by
    have h1 : (∑ x ∈ X, w x * f (realPt a)) = f (realPt a) := by
      rw [← Finset.sum_mul, hw1, one_mul]
    calc (∑ x ∈ X, w x * (f (realPt a) - f (realPt x)))
        = ∑ x ∈ X, (w x * f (realPt a) - w x * f (realPt x)) := by
          apply Finset.sum_congr rfl
          intro x _
          ring
      _ = (∑ x ∈ X, w x * f (realPt a)) - ∑ x ∈ X, w x * f (realPt x) := by
          rw [Finset.sum_sub_distrib]
      _ = f (realPt a) - f (realPt z) := by rw [h1, hfeval]
  have hsum_le : (∑ x ∈ X, w x * (f (realPt a) - f (realPt x))) ≤ 0 := by
    rw [hsum]
    linarith
  have hall : ∀ x ∈ X, w x * (f (realPt a) - f (realPt x)) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg hterm).mp
      (le_antisymm hsum_le (Finset.sum_nonneg hterm))
  have hw_eq : ∀ x ∈ X, x ≠ a → w x = 0 := by
    intro x hx hxa
    have h1 := hall x hx
    have h2 := hf x hx hxa
    rcases mul_eq_zero.mp h1 with h | h
    · exact h
    · linarith
  have hwa : w a = 1 := by
    have h1 : (∑ x ∈ X, w x) = w a :=
      Finset.sum_eq_single a (fun x hx hxa => hw_eq x hx hxa)
        (fun h => absurd ha h)
    rw [hw1] at h1
    exact h1.symm
  have hzz : realPt z = realPt a := by
    rw [← hwsum,
      Finset.sum_eq_single a
        (fun x hx hxa => by rw [hw_eq x hx hxa]; simp)
        (fun h => absurd ha h), hwa]
    simp
  exact hza (realPt_inj hzz)

lemma exists_sep_of_mem {n : ℕ} {X T : Finset (ZPoint n)}
    (hsupp : supported X) {a : ZPoint n} (ha : a ∈ X)
    (hT : ∀ z ∈ T, inHull X z ∧ z ≠ a) :
    ∃ f : LinearRow n, ∀ y ∈ X ∪ T, y ≠ a → f (realPt y) < f (realPt a) := by
  obtain ⟨f, hf⟩ := hsupp a ha
  refine ⟨f, ?_⟩
  intro y hy hya
  rcases Finset.mem_union.mp hy with hy | hy
  · exact hf y hy hya
  · exact apply_hull_lt ha hf (hT y hy).1 (hT y hy).2

noncomputable def wRow {n : ℕ} (w : Fin n → ℝ) : LinearRow n :=
  ∑ i, w i • ContinuousLinearMap.proj i

lemma wRow_apply {n : ℕ} (w : Fin n → ℝ) (p : Vect n) :
    wRow w p = ∑ i, w i * p i := by
  simp [wRow, Finset.sum_apply, smul_eq_mul]

noncomputable def coeffPoly {n : ℕ} (c : Fin n → ℝ) : Polynomial ℝ :=
  ∑ i, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)

lemma coeffPoly_eval {n : ℕ} (c : Fin n → ℝ) (t : ℝ) :
    (coeffPoly c).eval t = ∑ i, c i * t ^ (i : ℕ) := by
  simp [coeffPoly, Polynomial.eval_finsetSum]

lemma coeffPoly_coeff {n : ℕ} (c : Fin n → ℝ) (k : Fin n) :
    (coeffPoly c).coeff (k : ℕ) = c k := by
  unfold coeffPoly
  rw [Polynomial.finsetSum_coeff]
  rw [Finset.sum_eq_single k]
  · simp [Polynomial.coeff_C_mul_X_pow]
  · intro i _ hik
    have hval : (k : ℕ) ≠ (i : ℕ) := by
      intro h
      exact hik (Fin.ext h.symm)
    simp [Polynomial.coeff_C_mul_X_pow, hval]
  · simp

lemma coeffPoly_ne_zero {n : ℕ} {c : Fin n → ℝ} (hc : ∃ i, c i ≠ 0) :
    coeffPoly c ≠ 0 := by
  obtain ⟨k, hk⟩ := hc
  intro hzero
  apply hk
  have h1 := coeffPoly_coeff c k
  rw [hzero] at h1
  simp at h1
  exact h1.symm

lemma exists_eval_ne {ι : Type} (S : Finset ι) (P : ι → Polynomial ℝ)
    (hP : ∀ i ∈ S, P i ≠ 0) :
    ∃ t : ℝ, ∀ i ∈ S, (P i).eval t ≠ 0 := by
  have hBad : (⋃ i ∈ (S : Set ι), {t : ℝ | (P i).eval t = 0}).Finite := by
    apply Set.Finite.biUnion (Finset.finite_toSet S)
    intro i hi
    exact Polynomial.finite_setOf_isRoot (hP i (Finset.mem_coe.mp hi))
  obtain ⟨t, _, ht⟩ := Set.infinite_univ.exists_notMem_finite hBad
  refine ⟨t, fun i hi hroot => ht ?_⟩
  exact Set.mem_biUnion (Finset.mem_coe.mpr hi) hroot

lemma exists_eps {ι : Type} (S : Finset ι) (a b c : ι → ℝ)
    (h : ∀ i ∈ S, a i < b i) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ i ∈ S, a i + ε * c i < b i := by
  classical
  induction S using Finset.induction with
  | empty => exact ⟨1, one_pos, fun i hi => absurd hi (Finset.notMem_empty i)⟩
  | insert x S hx ih =>
    obtain ⟨ε0, hε0, hcond⟩ := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    have hxb : a x < b x := h x (Finset.mem_insert_self x S)
    set ε := min ε0 ((b x - a x) / (|c x| + 1)) with hεdef
    have hεpos : 0 < ε := by
      apply lt_min hε0
      apply div_pos (by linarith)
      have h1 : (0 : ℝ) ≤ |c x| := abs_nonneg _
      linarith
    refine ⟨ε, hεpos, ?_⟩
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hiS
    · have hεle : ε ≤ (b i - a i) / (|c i| + 1) := min_le_right _ _
      have habs : (0 : ℝ) < |c i| + 1 := by
        have h1 : (0 : ℝ) ≤ |c i| := abs_nonneg _
        linarith
      have hmul : ε * (|c i| + 1) ≤ b i - a i :=
        (le_div_iff₀ habs).mp hεle
      have hc1 : ε * c i ≤ ε * |c i| :=
        mul_le_mul_of_nonneg_left (le_abs_self _) (le_of_lt hεpos)
      have hc2 : ε * |c i| + ε = ε * (|c i| + 1) := by ring
      linarith
    · have hεle : ε ≤ ε0 := min_le_left _ _
      have hab : a i < b i := h i (Finset.mem_insert_of_mem hiS)
      have h0 := hcond i hiS
      by_cases hc : 0 ≤ c i
      · have h1 : ε * c i ≤ ε0 * c i :=
          mul_le_mul_of_nonneg_right hεle hc
        linarith
      · push_neg at hc
        have h1 : ε * c i < 0 := mul_neg_of_pos_of_neg hεpos hc
        linarith

lemma card_le_two_of_collinear {n : ℕ} {X S : Finset (ZPoint n)}
    (hsupp : supported X) (hSX : S ⊆ X) {u v : ZPoint n}
    (hd : realPt v - realPt u ≠ 0)
    (hcol : ∀ x ∈ S, ∃ r : ℝ,
      realPt x = realPt u + r • (realPt v - realPt u)) :
    S.card ≤ 2 := by
  by_contra hcard
  push_neg at hcard
  have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨a, haS⟩ := hSne
  have hcard1 : 1 < (S.erase a).card := by
    rw [Finset.card_erase_of_mem haS]
    omega
  obtain ⟨b, hbS⟩ := Finset.card_pos.mp (by omega : 0 < (S.erase a).card)
  rw [Finset.mem_erase] at hbS
  have hcard2 : 0 < ((S.erase a).erase b).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hbS.1, hbS.2⟩),
      Finset.card_erase_of_mem haS]
    omega
  obtain ⟨c, hcS⟩ := Finset.card_pos.mp hcard2
  rw [Finset.mem_erase, Finset.mem_erase] at hcS
  have haX : a ∈ X := hSX haS
  have hbX : b ∈ X := hSX hbS.2
  have hcX : c ∈ X := hSX hcS.2.2
  have hab : a ≠ b := fun h => hbS.1 h.symm
  have hac : a ≠ c := fun h => hcS.2.1 h.symm
  have hbc : b ≠ c := fun h => hcS.1 h.symm
  obtain ⟨ra, hra⟩ := hcol a haS
  obtain ⟨rb, hrb⟩ := hcol b hbS.2
  obtain ⟨rc, hrc⟩ := hcol c hcS.2.2
  have hrab : ra ≠ rb := by
    intro h
    apply hab
    apply realPt_inj
    rw [hra, hrb, h]
  have hrac : ra ≠ rc := by
    intro h
    apply hac
    apply realPt_inj
    rw [hra, hrc, h]
  have hrbc : rb ≠ rc := by
    intro h
    apply hbc
    apply realPt_inj
    rw [hrb, hrc, h]
  have key : ∀ {p q r : ZPoint n} {rp rq rr : ℝ},
      p ∈ X → q ∈ X → r ∈ X → p ≠ q → r ≠ q →
      realPt p = realPt u + rp • (realPt v - realPt u) →
      realPt q = realPt u + rq • (realPt v - realPt u) →
      realPt r = realPt u + rr • (realPt v - realPt u) →
      rp < rq → rq < rr → False := by
    intro p q r rp rq rr hpX hqX hrX hpq hrq hp hq hr h1 h2
    set lam : ℝ := (rr - rq) / (rr - rp) with hlamdef
    have hlam0 : 0 < lam := div_pos (by linarith) (by linarith)
    have hlam1 : lam < 1 := by
      rw [hlamdef, div_lt_one (by linarith)]
      linarith
    have hcombo : realPt q = lam • realPt p + (1 - lam) • realPt r := by
      rw [hp, hr, hq]
      ext i
      simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      rw [hlamdef]
      have hne : rr - rp ≠ 0 := ne_of_gt (by linarith)
      field_simp
      ring
    obtain ⟨f, hf⟩ := hsupp q hqX
    have hfp : f (realPt p) < f (realPt q) := hf p hpX hpq
    have hfr : f (realPt r) < f (realPt q) := hf r hrX hrq
    have hfeq : f (realPt q) =
        lam * f (realPt p) + (1 - lam) * f (realPt r) := by
      rw [hcombo]
      simp [map_add, map_smul, smul_eq_mul]
    have hlt : lam * f (realPt p) + (1 - lam) * f (realPt r) <
        lam * f (realPt q) + (1 - lam) * f (realPt q) :=
      add_lt_add (mul_lt_mul_of_pos_left hfp hlam0)
        (mul_lt_mul_of_pos_left hfr (by linarith))
    have hsum : lam * f (realPt q) + (1 - lam) * f (realPt q) =
        f (realPt q) := by ring
    linarith
  rcases lt_or_gt_of_ne hrab with h | h <;>
    rcases lt_or_gt_of_ne hrbc with h2 | h2
  · exact key haX hbX hcX hab (Ne.symm hbc) hra hrb hrc h h2
  · rcases lt_or_gt_of_ne hrac with h3 | h3
    · exact key haX hcX hbX hac hbc hra hrc hrb h3 h2
    · exact key hcX haX hbX (Ne.symm hac) (Ne.symm hab) hrc hra hrb h3 h
  · rcases lt_or_gt_of_ne hrac with h3 | h3
    · exact key hbX haX hcX (Ne.symm hab) (Ne.symm hac) hrb hra hrc h h3
    · exact key hbX hcX haX hbc hac hrb hrc hra h2 h3
  · exact key hcX hbX haX (Ne.symm hbc) hab hrc hrb hra h2 h


theorem prove_claim_5 : Audit.A7572.claim_5 := by
  intro n X u v hsupp hu hv huX hvX huv
  classical
  obtain ⟨k, hk⟩ : ∃ k, u k ≠ v k := by
    by_contra h
    push_neg at h
    exact huv (funext h)
  set d : Fin n → ℝ := fun i => (v i : ℝ) - (u i : ℝ) with hddef
  have hdk : d k ≠ 0 := by
    show (v k : ℝ) - (u k : ℝ) ≠ 0
    exact sub_ne_zero.mpr (by exact_mod_cast Ne.symm hk)
  set cf : ZPoint n → Fin n → ℝ := fun x i =>
    if i = k then 0
    else ((x i : ℝ) - (u i : ℝ)) - d i * (((x k : ℝ) - (u k : ℝ)) / d k)
    with hcfdef
  obtain ⟨t, ht⟩ := exists_eval_ne (X.filter fun x => coeffPoly (cf x) ≠ 0)
    (fun x => coeffPoly (cf x))
    (fun x hx => (Finset.mem_filter.mp hx).2)
  set Ssum : ℝ := ∑ j : Fin n, (if j = k then 0 else t ^ (j : ℕ) * d j)
    with hSsumdef
  set w : Fin n → ℝ := fun i => if i = k then -(Ssum / d k) else t ^ (i : ℕ)
    with hwdef
  set g : LinearRow n := wRow w with hgdef
  have hdiff : ∀ x, g (realPt x) - g (realPt u) = (coeffPoly (cf x)).eval t := by
    intro x
    have hgdiff : g (realPt x) - g (realPt u) =
        ∑ i : Fin n, w i * ((x i : ℝ) - (u i : ℝ)) := by
      rw [hgdef, wRow_apply, wRow_apply]
      simp only [realPt]
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [hgdiff, coeffPoly_eval,
      Finset.sum_eq_add_sum_sdiff_singleton k
        (fun i => w i * ((x i : ℝ) - (u i : ℝ)))
        (fun h => absurd (Finset.mem_univ k) h),
      Finset.sum_eq_add_sum_sdiff_singleton k
        (fun i => cf x i * t ^ (i : ℕ))
        (fun h => absurd (Finset.mem_univ k) h)]
    have hcfk : cf x k = 0 := by simp [hcfdef]
    rw [hcfk]
    simp only [zero_mul, add_zero]
    have hSsum : Ssum = ∑ i ∈ Finset.univ \ {k}, t ^ (i : ℕ) * d i := by
      rw [hSsumdef, Finset.sum_eq_add_sum_sdiff_singleton k
        (fun j => if j = k then (0 : ℝ) else t ^ (j : ℕ) * d j)
        (fun h => absurd (Finset.mem_univ k) h)]
      simp only [eq_self_iff_true, if_true, zero_add]
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.mem_sdiff, Finset.mem_singleton] at hi
      rw [if_neg hi.2]
    have herase : (∑ i ∈ Finset.univ \ {k}, cf x i * t ^ (i : ℕ)) =
        (∑ i ∈ Finset.univ \ {k}, w i * ((x i : ℝ) - (u i : ℝ))) -
        (((x k : ℝ) - (u k : ℝ)) / d k) * Ssum := by
      rw [hSsum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.mem_sdiff, Finset.mem_singleton] at hi
      have hik : i ≠ k := hi.2
      simp only [hcfdef, hwdef]
      rw [if_neg hik, if_neg hik]
      ring
    have hkterm : w k * ((x k : ℝ) - (u k : ℝ)) =
        -((((x k : ℝ) - (u k : ℝ)) / d k) * Ssum) := by
      simp only [hwdef, if_true]
      ring
    rw [herase, hkterm]
    ring
  have hgv : g (realPt v) = g (realPt u) := by
    have h1 := hdiff v
    have hdiv : ((v k : ℝ) - (u k : ℝ)) / d k = 1 := by
      show ((v k : ℝ) - (u k : ℝ)) / ((v k : ℝ) - (u k : ℝ)) = 1
      exact div_self (sub_ne_zero.mpr (by exact_mod_cast Ne.symm hk))
    have h2 : (coeffPoly (cf v)).eval t = 0 := by
      rw [coeffPoly_eval]
      apply Finset.sum_eq_zero
      intro i _
      by_cases hik : i = k
      · subst hik
        simp [hcfdef]
      · have hci : cf v i = 0 := by
          simp only [hcfdef]
          rw [if_neg hik, hdiv]
          show ((v i : ℝ) - (u i : ℝ)) - ((v i : ℝ) - (u i : ℝ)) * 1 = 0
          ring
        rw [hci]
        simp
    rw [h2] at h1
    linarith
  set A : Finset (ZPoint n) := X.filter (fun x => g (realPt x) < g (realPt u))
    with hAdef
  set B : Finset (ZPoint n) := X.filter (fun x => g (realPt u) < g (realPt x))
    with hBdef
  set O : Finset (ZPoint n) := X.filter (fun x => g (realPt x) = g (realPt u))
    with hOdef
  have hAX : A ⊆ X := Finset.filter_subset _ _
  have hBX : B ⊆ X := Finset.filter_subset _ _
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro x hxA hxB
    have h1 := (Finset.mem_filter.mp hxA).2
    have h2 := (Finset.mem_filter.mp hxB).2
    linarith
  have hOcard : O.card ≤ 2 := by
    apply card_le_two_of_collinear (u := u) (v := v) hsupp (Finset.filter_subset _ _)
    · intro h
      apply hk
      have h1 : (v k : ℝ) - (u k : ℝ) = 0 := by
        have h2 := congrFun h k
        simpa [realPt] using h2
      have h2 : (v k : ℝ) = (u k : ℝ) := by linarith
      exact_mod_cast h2.symm
    · intro x hxO
      obtain ⟨hxX, hgx⟩ := Finset.mem_filter.mp hxO
      have hpoly : coeffPoly (cf x) = 0 := by
        by_contra hne
        have hxF : x ∈ X.filter (fun x => coeffPoly (cf x) ≠ 0) :=
          Finset.mem_filter.mpr ⟨hxX, hne⟩
        have h1 := hdiff x
        rw [hgx, sub_self] at h1
        exact ht x hxF h1.symm
      have hcf0 : ∀ i, cf x i = 0 := by
        intro i
        have h1 := coeffPoly_coeff (cf x) i
        rw [hpoly] at h1
        simpa using h1.symm
      refine ⟨((x k : ℝ) - (u k : ℝ)) / d k, ?_⟩
      ext i
      by_cases hik : i = k
      · subst hik
        simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
          realPt]
        show (x i : ℝ) =
          (u i : ℝ) + (((x i : ℝ) - (u i : ℝ)) / d i) * ((v i : ℝ) - (u i : ℝ))
        have hdk2 : (v i : ℝ) - (u i : ℝ) = d i := rfl
        rw [hdk2]
        field_simp
        ring
      · have hci := hcf0 i
        simp only [hcfdef] at hci
        rw [if_neg hik] at hci
        simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
          realPt]
        show (x i : ℝ) =
          (u i : ℝ) + (((x k : ℝ) - (u k : ℝ)) / d k) * ((v i : ℝ) - (u i : ℝ))
        have hdi : d i = (v i : ℝ) - (u i : ℝ) := rfl
        rw [hdi] at hci
        linear_combination hci
  have hcard : X.card ≤ A.card + B.card + 2 := by
    have h1 : A.card +
        (X.filter fun x => ¬ g (realPt x) < g (realPt u)).card = X.card :=
      Finset.card_filter_add_card_filter_not (s := X) (p := fun x => g (realPt x) < g (realPt u))
    have h2 : (X.filter fun x => ¬ g (realPt x) < g (realPt u)) = O ∪ B := by
      rw [hOdef, hBdef]
      ext x
      simp only [Finset.mem_filter, Finset.mem_union]
      constructor
      · rintro ⟨hx, hnot⟩
        rcases lt_trichotomy (g (realPt x)) (g (realPt u)) with h | h | h
        · exact absurd h hnot
        · exact Or.inl ⟨hx, h⟩
        · exact Or.inr ⟨hx, h⟩
      · rintro (⟨hx, h⟩ | ⟨hx, h⟩)
        · exact ⟨hx, by rw [h]; exact lt_irrefl _⟩
        · exact ⟨hx, not_lt.mpr (le_of_lt h)⟩
    have h3 : Disjoint O B := by
      rw [Finset.disjoint_left]
      intro x hxO hxB
      have h1 := (Finset.mem_filter.mp hxO).2
      have h2 := (Finset.mem_filter.mp hxB).2
      linarith
    have h4 : (O ∪ B).card = O.card + B.card :=
      Finset.card_union_of_disjoint h3
    rw [h2, h4] at h1
    omega
  obtain ⟨h, hh⟩ : ∃ h : LinearRow n, h (realPt v) < h (realPt u) := by
    by_cases hcase : (v k : ℝ) < (u k : ℝ)
    · refine ⟨ContinuousLinearMap.proj k, ?_⟩
      simp only [ContinuousLinearMap.proj_apply, realPt]
      exact hcase
    · refine ⟨-ContinuousLinearMap.proj k, ?_⟩
      have hlt : (u k : ℝ) < (v k : ℝ) := by
        rcases lt_trichotomy (u k : ℝ) (v k : ℝ) with h1 | h1 | h1
        · exact h1
        · exfalso
          exact hk (by exact_mod_cast h1)
        · linarith
      simp only [ContinuousLinearMap.neg_apply, ContinuousLinearMap.proj_apply,
        realPt]
      linarith
  obtain ⟨ε, hε, hcond⟩ := exists_eps
    (((A ×ˢ {true}) ∪ (B ×ˢ {false})) ×ˢ Finset.univ)
    (fun i => if i.1.2 then g (realPt i.1.1) else -g (realPt i.1.1))
    (fun i => if i.1.2 then g (realPt u) else -g (realPt u))
    (fun i => if i.2 then h (realPt i.1.1) - h (realPt u)
      else -(h (realPt i.1.1) - h (realPt v)))
    (by
      intro i hi
      rw [Finset.mem_product] at hi
      obtain ⟨hi1, -⟩ := hi
      rw [Finset.mem_union] at hi1
      rcases hi1 with hi1 | hi1
      · rw [Finset.mem_product] at hi1
        obtain ⟨hxA, hside⟩ := hi1
        rw [Finset.mem_singleton] at hside
        have h1 := (Finset.mem_filter.mp hxA).2
        simp [hside, h1]
      · rw [Finset.mem_product] at hi1
        obtain ⟨hxB, hside⟩ := hi1
        rw [Finset.mem_singleton] at hside
        have h1 := (Finset.mem_filter.mp hxB).2
        simp [hside]
        linarith)
  have hcondA_u : ∀ x ∈ A,
      g (realPt x) + ε * (h (realPt x) - h (realPt u)) < g (realPt u) := by
    intro x hx
    have h1 := hcond ((x, true), true) (by simp [hx])
    simpa using h1
  have hcondA_v : ∀ x ∈ A,
      g (realPt x) + ε * (-(h (realPt x) - h (realPt v))) < g (realPt u) := by
    intro x hx
    have h1 := hcond ((x, true), false) (by simp [hx])
    simpa using h1
  have hcondB_u : ∀ x ∈ B,
      -g (realPt x) + ε * (h (realPt x) - h (realPt u)) < -g (realPt u) := by
    intro x hx
    have h1 := hcond ((x, false), true) (by simp [hx])
    simpa using h1
  have hcondB_v : ∀ x ∈ B,
      -g (realPt x) + ε * (-(h (realPt x) - h (realPt v))) < -g (realPt u) := by
    intro x hx
    have h1 := hcond ((x, false), false) (by simp [hx])
    simpa using h1
  have hev : ε * h (realPt v) < ε * h (realPt u) :=
    mul_lt_mul_of_pos_left hh hε
  have hsuppA : supported (insert u (insert v A)) := by
    intro p hp
    rcases Finset.mem_insert.mp hp with hpu | hp
    · rw [hpu]
      refine ⟨g + ε • h, ?_⟩
      intro y hy hne
      rcases Finset.mem_insert.mp hy with hyu | hy
      · exact absurd hyu hne
      · rcases Finset.mem_insert.mp hy with hyv | hyA
        · rw [hyv]
          simp only [ContinuousLinearMap.add_apply,
            ContinuousLinearMap.smul_apply, smul_eq_mul]
          linarith
        · have h1 := hcondA_u y hyA
          simp only [ContinuousLinearMap.add_apply,
            ContinuousLinearMap.smul_apply, smul_eq_mul]
          have heq : ε * (h (realPt y) - h (realPt u)) =
              ε * h (realPt y) - ε * h (realPt u) := by ring
          rw [heq] at h1
          linarith
    · rcases Finset.mem_insert.mp hp with hpv | hpA
      · rw [hpv]
        refine ⟨g - ε • h, ?_⟩
        intro y hy hne
        rcases Finset.mem_insert.mp hy with hyu | hy
        · rw [hyu]
          simp only [ContinuousLinearMap.sub_apply,
            ContinuousLinearMap.smul_apply, smul_eq_mul]
          linarith
        · rcases Finset.mem_insert.mp hy with hyv | hyA
          · exact absurd hyv hne
          · have h1 := hcondA_v y hyA
            simp only [ContinuousLinearMap.sub_apply,
              ContinuousLinearMap.smul_apply, smul_eq_mul]
            have heq : ε * (-(h (realPt y) - h (realPt v))) =
                -(ε * h (realPt y)) + ε * h (realPt v) := by ring
            rw [heq] at h1
            linarith
      · have hpX : p ∈ X := hAX hpA
        obtain ⟨f, hf⟩ := exists_sep_of_mem hsupp hpX (T := {u, v})
          (by
            intro w hw
            simp only [Finset.mem_insert, Finset.mem_singleton] at hw
            rcases hw with rfl | rfl
            · exact ⟨hu, fun h1 => huX (h1 ▸ hpX)⟩
            · exact ⟨hv, fun h1 => hvX (h1 ▸ hpX)⟩)
        refine ⟨f, ?_⟩
        intro y hy hne
        apply hf y _ hne
        rcases Finset.mem_insert.mp hy with hyu | hy
        · rw [hyu]
          simp
        · rcases Finset.mem_insert.mp hy with hyv | hyA
          · rw [hyv]
            simp
          · exact Finset.mem_union_left _ (hAX hyA)
  have hsuppB : supported (insert u (insert v B)) := by
    intro p hp
    rcases Finset.mem_insert.mp hp with hpu | hp
    · rw [hpu]
      refine ⟨-g + ε • h, ?_⟩
      intro y hy hne
      rcases Finset.mem_insert.mp hy with hyu | hy
      · exact absurd hyu hne
      · rcases Finset.mem_insert.mp hy with hyv | hyB
        · rw [hyv]
          simp only [ContinuousLinearMap.add_apply,
            ContinuousLinearMap.neg_apply, ContinuousLinearMap.smul_apply,
            smul_eq_mul]
          linarith
        · have h1 := hcondB_u y hyB
          simp only [ContinuousLinearMap.add_apply,
            ContinuousLinearMap.neg_apply, ContinuousLinearMap.smul_apply,
            smul_eq_mul]
          have heq : ε * (h (realPt y) - h (realPt u)) =
              ε * h (realPt y) - ε * h (realPt u) := by ring
          rw [heq] at h1
          linarith
    · rcases Finset.mem_insert.mp hp with hpv | hpB
      · rw [hpv]
        refine ⟨-g - ε • h, ?_⟩
        intro y hy hne
        rcases Finset.mem_insert.mp hy with hyu | hy
        · rw [hyu]
          simp only [ContinuousLinearMap.sub_apply,
            ContinuousLinearMap.neg_apply, ContinuousLinearMap.smul_apply,
            smul_eq_mul]
          linarith
        · rcases Finset.mem_insert.mp hy with hyv | hyB
          · exact absurd hyv hne
          · have h1 := hcondB_v y hyB
            simp only [ContinuousLinearMap.sub_apply,
              ContinuousLinearMap.neg_apply, ContinuousLinearMap.smul_apply,
              smul_eq_mul]
            have heq : ε * (-(h (realPt y) - h (realPt v))) =
                -(ε * h (realPt y)) + ε * h (realPt v) := by ring
            rw [heq] at h1
            linarith
      · have hpX : p ∈ X := hBX hpB
        obtain ⟨f, hf⟩ := exists_sep_of_mem hsupp hpX (T := {u, v})
          (by
            intro w hw
            simp only [Finset.mem_insert, Finset.mem_singleton] at hw
            rcases hw with rfl | rfl
            · exact ⟨hu, fun h1 => huX (h1 ▸ hpX)⟩
            · exact ⟨hv, fun h1 => hvX (h1 ▸ hpX)⟩)
        refine ⟨f, ?_⟩
        intro y hy hne
        apply hf y _ hne
        rcases Finset.mem_insert.mp hy with hyu | hy
        · rw [hyu]
          simp
        · rcases Finset.mem_insert.mp hy with hyv | hyB
          · rw [hyv]
            simp
          · exact Finset.mem_union_left _ (hBX hyB)
  exact ⟨A, B, hAX, hBX, hdisj, hcard, hsuppA, hsuppB⟩

end Sub.S9371
