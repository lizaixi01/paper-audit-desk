import Mathlib
import Audit.A7572

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9369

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

theorem prove_claim_4 : Audit.A7572.claim_4 := by
  intro n X z hsupp hz hzX
  classical
  have hP : ∀ x ∈ X, coeffPoly (fun i => (x i : ℝ) - (z i : ℝ)) ≠ 0 := by
    intro x hx
    apply coeffPoly_ne_zero
    by_contra h
    push_neg at h
    apply hzX
    have hxz : x = z := by
      funext i
      have h1 := h i
      have h2 : (x i : ℝ) = (z i : ℝ) := by linarith
      exact_mod_cast h2
    rw [← hxz]
    exact hx
  obtain ⟨t, ht⟩ := exists_eval_ne X
    (fun x => coeffPoly (fun i => (x i : ℝ) - (z i : ℝ))) hP
  set f : LinearRow n := wRow (fun i => t ^ (i : ℕ)) with hfdef
  have hfne : ∀ x ∈ X, f (realPt x) ≠ f (realPt z) := by
    intro x hx heq
    apply ht x hx
    rw [coeffPoly_eval]
    have h1 : (∑ i, ((x i : ℝ) - (z i : ℝ)) * t ^ (i : ℕ)) =
        (∑ i : Fin n, t ^ (i : ℕ) * (x i : ℝ)) - ∑ i : Fin n, t ^ (i : ℕ) * (z i : ℝ) := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [h1]
    have h2 : f (realPt x) = ∑ i : Fin n, t ^ (i : ℕ) * (x i : ℝ) := by
      rw [hfdef, wRow_apply]
      rfl
    have h3 : f (realPt z) = ∑ i : Fin n, t ^ (i : ℕ) * (z i : ℝ) := by
      rw [hfdef, wRow_apply]
      rfl
    rw [h2, h3] at heq
    rw [heq, sub_self]
  refine ⟨X.filter (fun x => f (realPt x) < f (realPt z)),
    X.filter (fun x => f (realPt z) < f (realPt x)), ?_, ?_, ?_, ?_⟩
  · rw [Finset.disjoint_left]
    intro x hxA hxB
    have h1 := (Finset.mem_filter.mp hxA).2
    have h2 := (Finset.mem_filter.mp hxB).2
    linarith
  · ext x
    simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨h, -⟩ | ⟨h, -⟩) <;> exact h
    · intro hx
      rcases lt_or_gt_of_ne (hfne x hx) with h | h
      · exact Or.inl ⟨hx, h⟩
      · exact Or.inr ⟨hx, h⟩
  · intro p hp
    rcases Finset.mem_insert.mp hp with rfl | hpA
    · refine ⟨f, ?_⟩
      intro y hy hne
      rcases Finset.mem_insert.mp hy with rfl | hyA
      · exact absurd rfl hne
      · exact (Finset.mem_filter.mp hyA).2
    · have hpX : p ∈ X := (Finset.mem_filter.mp hpA).1
      obtain ⟨g, hg⟩ := exists_sep_of_mem hsupp hpX (T := {z})
        (by
          intro w hw
          rw [Finset.mem_singleton] at hw
          subst hw
          exact ⟨hz, fun h => hzX (h ▸ hpX)⟩)
      refine ⟨g, ?_⟩
      intro y hy hne
      apply hg y _ hne
      rcases Finset.mem_insert.mp hy with rfl | hyA
      · simp
      · exact Finset.mem_union_left _ (Finset.mem_filter.mp hyA).1
  · intro p hp
    rcases Finset.mem_insert.mp hp with rfl | hpB
    · refine ⟨-f, ?_⟩
      intro y hy hne
      rcases Finset.mem_insert.mp hy with rfl | hyB
      · exact absurd rfl hne
      · have h1 := (Finset.mem_filter.mp hyB).2
        simp only [ContinuousLinearMap.neg_apply]
        linarith
    · have hpX : p ∈ X := (Finset.mem_filter.mp hpB).1
      obtain ⟨g, hg⟩ := exists_sep_of_mem hsupp hpX (T := {z})
        (by
          intro w hw
          rw [Finset.mem_singleton] at hw
          subst hw
          exact ⟨hz, fun h => hzX (h ▸ hpX)⟩)
      refine ⟨g, ?_⟩
      intro y hy hne
      apply hg y _ hne
      rcases Finset.mem_insert.mp hy with rfl | hyB
      · simp
      · exact Finset.mem_union_left _ (Finset.mem_filter.mp hyB).1

end Sub.S9369
