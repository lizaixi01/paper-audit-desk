import Mathlib
import Audit.A8681

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9307

open Audit.A8681
open Classical

theorem w56_det_piecewise {F : Type*} [Field F] {l : ℕ}
    (M : Matrix (Fin l) (Fin l) F) (u : Fin l → F) (s : Finset (Fin l)) :
    (Matrix.of (s.piecewise (fun i => M i) (fun i => u i • Pi.single i 1))).det =
      (∏ i ∈ sᶜ, u i) * lcdMinor M sᶜ := by
  classical
  set A := Matrix.of (s.piecewise (fun i => M i) (fun i => u i • Pi.single i 1)) with hA
  set e : {x // x ∈ s} ⊕ {x // x ∉ s} ≃ Fin l :=
    Equiv.sumCompl (fun x => x ∈ s) with he
  have hblock : A.submatrix e e =
      Matrix.fromBlocks (M.submatrix Subtype.val Subtype.val)
        (M.submatrix (fun x : {x // x ∈ s} => x.1) (fun x : {x // x ∉ s} => x.1))
        0 (Matrix.diagonal fun x : {x // x ∉ s} => u x.1) := by
    ext i j
    cases i with
    | inl i =>
      cases j with
      | inl j =>
        simp [hA, he, Equiv.sumCompl, Finset.piecewise, i.2]
      | inr j =>
        simp [hA, he, Equiv.sumCompl, Finset.piecewise, i.2]
    | inr i =>
      cases j with
      | inl j =>
        have hij : j.1 ≠ i.1 := by
          intro h
          apply i.2
          rw [← h]
          exact j.2
        have hi : i.1 ∉ s := i.2
        simp [hA, he, Equiv.sumCompl, Finset.piecewise, hi, Pi.single_apply, hij]
      | inr j =>
        have hi : i.1 ∉ s := i.2
        by_cases hij : i = j
        · subst hij
          simp [hA, he, Equiv.sumCompl, Finset.piecewise, hi, Pi.single_apply]
        · have hval : j.1 ≠ i.1 := fun h => hij (Subtype.ext h.symm)
          simp [hA, he, Equiv.sumCompl, Finset.piecewise, hi, Pi.single_apply,
            hval, hij]
  have hdet : A.det = (M.submatrix (fun x : {x // x ∈ s} => x.1) (fun x : {x // x ∈ s} => x.1)).det *
      ∏ x : {x // x ∉ s}, u x.1 := by
    have h1 := Matrix.det_submatrix_equiv_self e A
    rw [hblock, Matrix.det_fromBlocks_zero₂₁, Matrix.det_diagonal] at h1
    rw [← h1]
  have hminor : lcdMinor M sᶜ = (M.submatrix (fun x : {x // x ∈ s} => x.1) (fun x : {x // x ∈ s} => x.1)).det := by
    unfold lcdMinor
    set e2 : {x // x ∈ s} ≃ {x // x ∉ sᶜ} :=
      Equiv.subtypeEquivRight (fun x => by simp) with he2
    have h1 := Matrix.det_submatrix_equiv_self e2
      (M.submatrix (fun x : {x // x ∉ sᶜ} => x.1) (fun x : {x // x ∉ sᶜ} => x.1))
    rw [Matrix.submatrix_submatrix] at h1
    have hcomp : (fun x : {x // x ∉ sᶜ} => x.1) ∘ e2 =
        fun x : {x // x ∈ s} => x.1 := rfl
    rw [hcomp] at h1
    exact h1.symm
  rw [hdet, hminor]
  have hprod : ∏ x : {x // x ∉ s}, u x.1 = ∏ i ∈ sᶜ, u i := by
    rw [← Finset.prod_attach sᶜ u]
    exact Fintype.prod_equiv
      (Equiv.subtypeEquivRight (fun x => by simp [Finset.mem_compl])) _ _
      (fun x => rfl)
  rw [hprod]
  ring

theorem w56_det_add_diagonal {F : Type*} [Field F] {l : ℕ}
    (M : Matrix (Fin l) (Fin l) F) (u : Fin l → F) :
    (M + Matrix.diagonal u).det =
      ∑ s : Finset (Fin l), (∏ i ∈ sᶜ, u i) * lcdMinor M sᶜ := by
  classical
  have hrows : (fun i => (M + Matrix.diagonal u) i) =
      (fun i => M i) + (fun i => u i • Pi.single i 1) := by
    funext i j
    by_cases hij : i = j
    · subst hij
      simp [Matrix.add_apply, Matrix.diagonal]
    · have hji : j ≠ i := fun h => hij h.symm
      simp [Matrix.add_apply, Matrix.diagonal, hij, hji, Pi.single_apply]
  have h1 : (M + Matrix.diagonal u).det =
      Matrix.detRowAlternating (fun i => (M + Matrix.diagonal u) i) := rfl
  rw [h1, hrows, AlternatingMap.map_add_univ]
  exact Finset.sum_congr rfl fun s _ => w56_det_piecewise M u s

theorem aux_claim_1_helper : Audit.A8681.claim_1 := by
  intro F _ l M t ht hM u j hj1 hj2 hcard
  classical
  set J := Finset.univ.filter (fun i => u i ≠ 0) with hJ
  rw [w56_det_add_diagonal]
  rw [Finset.sum_eq_single Jᶜ]
  · simp [compl_compl]
  · intro s _ hs
    have hne : sᶜ ≠ J := by
      intro h
      apply hs
      have := congrArg (fun x : Finset (Fin l) => xᶜ) h
      rwa [compl_compl] at this
    by_cases hsub : sᶜ ⊆ J
    · have hlt : sᶜ.card < J.card :=
        Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩)
      have hle : sᶜ.card ≤ t := by
        rw [hcard] at hlt
        omega
      rw [hM sᶜ hle, mul_zero]
    · obtain ⟨i, hi, hiJ⟩ := Finset.not_subset.mp hsub
      have hui : u i = 0 := by
        by_contra h
        apply hiJ
        simp [hJ, h]
      rw [Finset.prod_eq_zero hi hui, zero_mul]
  · simp

theorem w56_span_eq_zero_of_det {F : Type*} [Field F] {ι : Type*} [Fintype ι]
    [DecidableEq ι] {n : ℕ}
    (G : Matrix ι (Fin n) F) (w : ι → Fin n → F)
    (hdet : (Matrix.of fun i l => ∑ j, G i j * w l j).det ≠ 0)
    (c : Fin n → F) (hc : c ∈ Submodule.span F (Set.range fun i => G i))
    (horth : ∀ l, ∑ j, c j * w l j = 0) : c = 0 := by
  classical
  obtain ⟨x, hx⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp hc
  have hvec : Matrix.vecMul x (Matrix.of fun i l => ∑ j, G i j * w l j) = 0 := by
    funext l
    have h1 : ∑ j, c j * w l j = 0 := horth l
    have hcj : ∀ j, c j = ∑ i, x i * G i j := by
      intro j
      rw [← hx]
      simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Matrix.vecMul_apply]
    simp only [dotProduct, Matrix.col_apply, Matrix.of_apply]
    simp only [Pi.zero_apply]
    rw [← h1]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => by
      rw [hcj j, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => by ring
  have hx0 : x = 0 := by
    by_contra h
    exact hdet ((Matrix.exists_vecMul_eq_zero_iff).mp ⟨x, h, hvec⟩)
  rw [← hx, hx0]
  simp

theorem w56_finrank_span_rows {F : Type*} [Field F] {ι : Type*} [Fintype ι]
    [DecidableEq ι] {n : ℕ}
    (G : Matrix ι (Fin n) F) (B : Matrix (Fin n) ι F)
    (hdet : (G * B).det ≠ 0) :
    Module.finrank F (Submodule.span F (Set.range fun i => G i)) =
      Fintype.card ι := by
  classical
  have hrank : (G * B).rank = Fintype.card ι :=
    Matrix.rank_of_det_ne_zero hdet
  have hle1 : Fintype.card ι ≤ G.rank :=
    hrank.symm.le.trans (Matrix.rank_mul_le_left G B)
  have hle2 : G.rank ≤ Fintype.card ι := Matrix.rank_le_card_height G
  have hGrank : G.rank = Fintype.card ι := le_antisymm hle2 hle1
  rw [Matrix.rank_eq_finrank_span_row] at hGrank
  have hrow : (fun i => G i) = G.row := rfl
  rw [hrow]
  exact hGrank

theorem w56_lcd_span_rows {F : Type*} [Field F] {ι : Type*} [Fintype ι]
    [DecidableEq ι] {n : ℕ}
    (G : Matrix ι (Fin n) F) (hdet : (G * G.transpose).det ≠ 0) :
    lcdIsLCD (Submodule.span F (Set.range fun i => G i)) := by
  intro c hc horth
  apply w56_span_eq_zero_of_det G (fun l j => G l j) _ c hc
  · intro l
    exact horth (G l) (Submodule.subset_span ⟨l, rfl⟩)
  · have heq : (Matrix.of fun i l => ∑ j, G i j * G l j) = G * G.transpose := by
      ext i l
      simp [Matrix.mul_apply, Matrix.transpose_apply]
    rwa [heq]

theorem w56_herm_lcd_span_rows {K : Type*} [Field K] (conj : K → K)
    {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}
    (G : Matrix ι (Fin n) K)
    (hdet : (G * (Matrix.of fun i j => conj (G i j)).transpose).det ≠ 0) :
    lcdIsHermLCD conj (Submodule.span K (Set.range fun i => G i)) := by
  intro c hc horth
  apply w56_span_eq_zero_of_det G (fun l j => conj (G l j)) _ c hc
  · intro l
    exact horth (G l) (Submodule.subset_span ⟨l, rfl⟩)
  · have heq : (Matrix.of fun i l => ∑ j, G i j * conj (G l j)) =
        G * (Matrix.of fun i j => conj (G i j)).transpose := by
      ext i l
      simp [Matrix.mul_apply, Matrix.transpose_apply]
    rwa [heq]

theorem w56_scaled_span {F : Type*} [Field F] {k n : ℕ}
    (G : Matrix (Fin k) (Fin n) F) (a : Fin n → F) :
    lcdScaled (Submodule.span F (Set.range fun i => G i)) a =
      Submodule.span F (Set.range fun i =>
        (Matrix.of fun i j => G i j * a j : Matrix (Fin k) (Fin n) F) i) := by
  classical
  unfold lcdScaled
  rw [Submodule.map_span]
  congr 1
  ext y
  constructor
  · rintro ⟨z, ⟨i, rfl⟩, rfl⟩
    refine ⟨i, ?_⟩
    funext j
    simp [lcdDiag, mul_comm]
  · rintro ⟨i, rfl⟩
    refine ⟨G i, ⟨i, rfl⟩, ?_⟩
    funext j
    simp [lcdDiag, mul_comm]

theorem w56_wt_diag {F : Type*} [Field F] {n : ℕ} (a c : Fin n → F)
    (ha : ∀ j, a j ≠ 0) : lcdWt (lcdDiag a c) = lcdWt c := by
  classical
  unfold lcdWt
  congr 1
  ext i
  simp [lcdDiag, ha i]

theorem w56_params_scaled {F : Type*} [Field F] {n k d : ℕ}
    (C : Submodule F (Fin n → F)) (a : Fin n → F) (ha : ∀ j, a j ≠ 0) :
    lcdParams (lcdScaled C a) k d ↔ lcdParams C k d := by
  classical
  have hinj : Function.Injective (lcdDiag a) := by
    intro c c' h
    funext i
    have hi : a i * c i = a i * c' i := by
      have := congrFun h i
      simpa [lcdDiag] using this
    exact mul_left_cancel₀ (ha i) hi
  have hfin : Module.finrank F (lcdScaled C a) = Module.finrank F C := by
    unfold lcdScaled
    exact (C.equivMapOfInjective (lcdDiag a) hinj).finrank_eq.symm
  have hmem : ∀ c', c' ∈ lcdScaled C a ↔ ∃ c ∈ C, lcdDiag a c = c' := by
    intro c'
    unfold lcdScaled
    simp [Submodule.mem_map]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨by rw [← hfin, h1], ?_, ?_⟩
    · intro c hc hc0
      have hmemc : lcdDiag a c ∈ lcdScaled C a := (hmem _).mpr ⟨c, hc, rfl⟩
      have hne : lcdDiag a c ≠ 0 := by
        intro h
        apply hc0
        funext i
        have hi : a i * c i = 0 := by
          have := congrFun h i
          simpa [lcdDiag] using this
        exact (mul_eq_zero.mp hi).resolve_left (ha i)
      have := h2 _ hmemc hne
      rwa [w56_wt_diag a c ha] at this
    · rcases h3 with h | ⟨c', hc', hw⟩
      · exact Or.inl h
      · obtain ⟨c, hc, rfl⟩ := (hmem c').mp hc'
        exact Or.inr ⟨c, hc, by rwa [w56_wt_diag a c ha] at hw⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨by rw [hfin, h1], ?_, ?_⟩
    · intro c' hc' hc0
      obtain ⟨c, hc, rfl⟩ := (hmem c').mp hc'
      have hne : c ≠ 0 := by
        intro h
        apply hc0
        rw [h]
        funext i
        simp [lcdDiag]
      have := h2 c hc hne
      rwa [w56_wt_diag a c ha]
    · rcases h3 with h | ⟨c, hc, hw⟩
      · exact Or.inl h
      · exact Or.inr ⟨lcdDiag a c, (hmem _).mpr ⟨c, hc, rfl⟩,
          by rw [w56_wt_diag a c ha, hw]⟩

theorem w56_gram_scaled {F : Type*} [Field F] {k n : ℕ}
    (e : Fin k → Fin n) (he : Function.Injective e)
    (G : Matrix (Fin k) (Fin n) F)
    (hsys : ∀ i j, G i (e j) = if i = j then 1 else 0)
    (a : Fin n → F) (haout : ∀ j, (∀ i, j ≠ e i) → a j = 1 ∨ a j = -1) :
    (Matrix.of fun i j => G i j * a j : Matrix (Fin k) (Fin n) F) *
        (Matrix.of fun i j => G i j * a j : Matrix (Fin k) (Fin n) F).transpose =
      G * G.transpose + Matrix.diagonal (fun i => a (e i) ^ 2 - 1) := by
  classical
  ext i l
  have hsplit : ∑ j, (G i j * a j) * (G l j * a j) =
      ∑ j, G i j * G l j + ∑ j, (a j ^ 2 - 1) * (G i j * G l j) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hsum : ∑ j, (a j ^ 2 - 1) * (G i j * G l j) =
      ∑ m, (a (e m) ^ 2 - 1) * (G i (e m) * G l (e m)) := by
    calc ∑ j, (a j ^ 2 - 1) * (G i j * G l j)
        = ∑ j ∈ Finset.univ.image e, (a j ^ 2 - 1) * (G i j * G l j) := by
          apply (Finset.sum_subset (Finset.subset_univ _) _).symm
          intro j _ hj
          have hne : ∀ m, j ≠ e m := by
            intro m hm
            apply hj
            exact Finset.mem_image.mpr ⟨m, Finset.mem_univ m, hm.symm⟩
          rcases haout j hne with h | h <;> simp [h]
      _ = ∑ m, (a (e m) ^ 2 - 1) * (G i (e m) * G l (e m)) :=
          Finset.sum_image (fun x _ y _ h => he h)
  have hdiag : ∑ m, (a (e m) ^ 2 - 1) * (G i (e m) * G l (e m)) =
      if i = l then a (e i) ^ 2 - 1 else 0 := by
    by_cases hil : i = l
    · subst hil
      rw [if_pos rfl]
      rw [Finset.sum_eq_single i]
      · simp [hsys]
      · intro m _ hm
        have : G i (e m) = 0 := by
          rw [hsys i m, if_neg (fun h => hm h.symm)]
        simp [this]
      · simp
    · rw [if_neg hil]
      apply Finset.sum_eq_zero
      intro m _
      by_cases hm : i = m
      · subst hm
        have : G l (e i) = 0 := by
          rw [hsys l i, if_neg (fun h => hil h.symm)]
        simp [this]
      · have : G i (e m) = 0 := by
          rw [hsys i m, if_neg hm]
        simp [this]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
    Matrix.add_apply, Matrix.diagonal]
  rw [hsplit, hsum, hdiag]

theorem w56_construction {F : Type*} [Field F] {k n : ℕ}
    (e : Fin k → Fin n) (he : Function.Injective e)
    (G : Matrix (Fin k) (Fin n) F) (C : Submodule F (Fin n → F))
    (hC : C = Submodule.span F (Set.range fun i => G i))
    (hsys : ∀ i j, G i (e j) = if i = j then 1 else 0)
    (t : ℕ) (ht : t < k)
    (hM : ∀ I : Finset (Fin k), I.card ≤ t → lcdMinor (G * G.transpose) I = 0)
    (J : Finset (Fin k)) (hJcard : J.card = t + 1)
    (hJminor : lcdMinor (G * G.transpose) J ≠ 0)
    (a : Fin n → F)
    (haJ : ∀ j ∈ J, a (e j) ≠ 1 ∧ a (e j) ≠ -1)
    (haout : ∀ j, (∀ i ∈ J, j ≠ e i) → a j = 1 ∨ a j = -1) :
    lcdIsLCD (lcdScaled C a) ∧ Module.finrank F (lcdScaled C a) = k := by
  classical
  set G' : Matrix (Fin k) (Fin n) F := Matrix.of fun i j => G i j * a j with hG'
  set u : Fin k → F := fun i => a (e i) ^ 2 - 1 with hu
  have hsupp : Finset.univ.filter (fun i => u i ≠ 0) = J := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hi
      by_contra hiJ
      have hne : ∀ m ∈ J, e i ≠ e m := by
        intro m hm h
        exact hiJ (he h ▸ hm)
      rcases haout (e i) hne with h | h <;> simp [hu, h] at hi
    · intro hiJ
      have h1 := (haJ i hiJ).1
      have h2 := (haJ i hiJ).2
      intro hzero
      have hsq : a (e i) ^ 2 = 1 := by
        have : a (e i) ^ 2 - 1 = 0 := hzero
        exact sub_eq_zero.mp this
      have hfact : (a (e i) - 1) * (a (e i) + 1) = 0 := by
        have : (a (e i) - 1) * (a (e i) + 1) = a (e i) ^ 2 - 1 := by ring
        rw [this, hsq]
        simp
      rcases mul_eq_zero.mp hfact with h | h
      · exact h1 (sub_eq_zero.mp h)
      · exact h2 (by
          have : a (e i) = -1 := by
            have h' : a (e i) + 1 = 0 := h
            exact eq_neg_of_add_eq_zero_left h'
          exact this)
  have haout' : ∀ j, (∀ i, j ≠ e i) → a j = 1 ∨ a j = -1 := by
    intro j hj
    exact haout j (fun i _ => hj i)
  have hgram : G' * G'.transpose = G * G.transpose + Matrix.diagonal u :=
    w56_gram_scaled e he G hsys a haout'
  have hdet : (G' * G'.transpose).det ≠ 0 := by
    rw [hgram]
    have h1 := aux_claim_1_helper (G * G.transpose) t ht hM u (t + 1)
      (by omega) le_rfl (by rw [hsupp, hJcard])
    rw [h1, hsupp]
    apply mul_ne_zero _ hJminor
    apply Finset.prod_ne_zero_iff.mpr
    intro i hi
    have : i ∈ Finset.univ.filter (fun i => u i ≠ 0) := by
      rw [hsupp]
      exact hi
    exact (Finset.mem_filter.mp this).2
  have hscaled : lcdScaled C a =
      Submodule.span F (Set.range fun i => G' i) := by
    rw [hC]
    exact w56_scaled_span G a
  constructor
  · rw [hscaled]
    exact w56_lcd_span_rows G' hdet
  · rw [hscaled]
    have h := w56_finrank_span_rows G' G'.transpose hdet
    simpa using h

theorem w56_herm_gram_scaled {K : Type*} [Field K] (conj : K → K)
    (hconj_mul : ∀ x y, conj (x * y) = conj x * conj y)
    (hconj_one : conj 1 = 1) (hconj_zero : conj 0 = 0)
    {k n : ℕ} (e : Fin k → Fin n) (he : Function.Injective e)
    (G : Matrix (Fin k) (Fin n) K)
    (hsys : ∀ i j, G i (e j) = if i = j then 1 else 0)
    (a : Fin n → K) (haout : ∀ j, (∀ i, j ≠ e i) → a j * conj (a j) = 1) :
    (Matrix.of fun i j => G i j * a j : Matrix (Fin k) (Fin n) K) *
        (Matrix.of fun i j => conj ((Matrix.of fun i j => G i j * a j :
          Matrix (Fin k) (Fin n) K) i j)).transpose =
      G * (Matrix.of fun i j => conj (G i j)).transpose +
        Matrix.diagonal (fun i => a (e i) * conj (a (e i)) - 1) := by
  classical
  ext i l
  have hsplit : ∑ j, (G i j * a j) * conj (G l j * a j) =
      ∑ j, G i j * conj (G l j) +
        ∑ j, (a j * conj (a j) - 1) * (G i j * conj (G l j)) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by
      rw [hconj_mul]
      ring
  have hsum : ∑ j, (a j * conj (a j) - 1) * (G i j * conj (G l j)) =
      ∑ m, (a (e m) * conj (a (e m)) - 1) * (G i (e m) * conj (G l (e m))) := by
    calc ∑ j, (a j * conj (a j) - 1) * (G i j * conj (G l j))
        = ∑ j ∈ Finset.univ.image e,
            (a j * conj (a j) - 1) * (G i j * conj (G l j)) := by
          apply (Finset.sum_subset (Finset.subset_univ _) _).symm
          intro j _ hj
          have hne : ∀ m, j ≠ e m := by
            intro m hm
            apply hj
            exact Finset.mem_image.mpr ⟨m, Finset.mem_univ m, hm.symm⟩
          simp [haout j hne]
      _ = ∑ m, (a (e m) * conj (a (e m)) - 1) *
            (G i (e m) * conj (G l (e m))) :=
          Finset.sum_image (fun x _ y _ h => he h)
  have hdiag : ∑ m, (a (e m) * conj (a (e m)) - 1) *
        (G i (e m) * conj (G l (e m))) =
      if i = l then a (e i) * conj (a (e i)) - 1 else 0 := by
    by_cases hil : i = l
    · subst hil
      rw [if_pos rfl]
      rw [Finset.sum_eq_single i]
      · simp [hsys, hconj_one]
      · intro m _ hm
        have : G i (e m) = 0 := by
          rw [hsys i m, if_neg (fun h => hm h.symm)]
        simp [this]
      · simp
    · rw [if_neg hil]
      apply Finset.sum_eq_zero
      intro m _
      by_cases hm : i = m
      · subst hm
        have : G l (e i) = 0 := by
          rw [hsys l i, if_neg (fun h => hil h.symm)]
        simp [this, hconj_zero]
      · have : G i (e m) = 0 := by
          rw [hsys i m, if_neg hm]
        simp [this]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
    Matrix.add_apply, Matrix.diagonal]
  rw [hsplit, hsum, hdiag]

theorem w56_herm_construction {K : Type*} [Field K] (conj : K → K)
    (hconj_mul : ∀ x y, conj (x * y) = conj x * conj y)
    (hconj_one : conj 1 = 1) (hconj_zero : conj 0 = 0)
    {k n : ℕ} (e : Fin k → Fin n) (he : Function.Injective e)
    (G : Matrix (Fin k) (Fin n) K) (C : Submodule K (Fin n → K))
    (hC : C = Submodule.span K (Set.range fun i => G i))
    (hsys : ∀ i j, G i (e j) = if i = j then 1 else 0)
    (t : ℕ) (ht : t < k)
    (hM : ∀ I : Finset (Fin k), I.card ≤ t →
      lcdMinor (G * (Matrix.of fun i j => conj (G i j)).transpose) I = 0)
    (J : Finset (Fin k)) (hJcard : J.card = t + 1)
    (hJminor : lcdMinor (G * (Matrix.of fun i j => conj (G i j)).transpose) J ≠ 0)
    (a : Fin n → K)
    (haJ : ∀ j ∈ J, a (e j) * conj (a (e j)) ≠ 1)
    (haout : ∀ j, (∀ i ∈ J, j ≠ e i) → a j * conj (a j) = 1) :
    lcdIsHermLCD conj (lcdScaled C a) ∧
      Module.finrank K (lcdScaled C a) = k := by
  classical
  set G' : Matrix (Fin k) (Fin n) K := Matrix.of fun i j => G i j * a j with hG'
  set u : Fin k → K := fun i => a (e i) * conj (a (e i)) - 1 with hu
  have hsupp : Finset.univ.filter (fun i => u i ≠ 0) = J := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hi
      by_contra hiJ
      have hne : ∀ m ∈ J, e i ≠ e m := by
        intro m hm h
        exact hiJ (he h ▸ hm)
      have h := haout (e i) hne
      simp [hu, h] at hi
    · intro hiJ
      intro hzero
      apply haJ i hiJ
      have : a (e i) * conj (a (e i)) - 1 = 0 := hzero
      exact sub_eq_zero.mp this
  have haout' : ∀ j, (∀ i, j ≠ e i) → a j * conj (a j) = 1 := by
    intro j hj
    exact haout j (fun i _ => hj i)
  have hgram : G' * (Matrix.of fun i j => conj (G' i j)).transpose =
      G * (Matrix.of fun i j => conj (G i j)).transpose +
        Matrix.diagonal u :=
    w56_herm_gram_scaled conj hconj_mul hconj_one hconj_zero e he G hsys a haout'
  have hdet : (G' * (Matrix.of fun i j => conj (G' i j)).transpose).det ≠ 0 := by
    rw [hgram]
    have h1 := aux_claim_1_helper
      (G * (Matrix.of fun i j => conj (G i j)).transpose) t ht hM u (t + 1)
      (by omega) le_rfl (by rw [hsupp, hJcard])
    rw [h1, hsupp]
    apply mul_ne_zero _ hJminor
    apply Finset.prod_ne_zero_iff.mpr
    intro i hi
    have : i ∈ Finset.univ.filter (fun i => u i ≠ 0) := by
      rw [hsupp]
      exact hi
    exact (Finset.mem_filter.mp this).2
  have hscaled : lcdScaled C a =
      Submodule.span K (Set.range fun i => G' i) := by
    rw [hC]
    exact w56_scaled_span G a
  constructor
  · rw [hscaled]
    exact w56_herm_lcd_span_rows conj G' hdet
  · rw [hscaled]
    have h := w56_finrank_span_rows G'
      (Matrix.of fun i j => conj (G' i j)).transpose hdet
    simpa using h

theorem w56_finrank_le_of_disjoint {F : Type*} [Field F] {n k t : ℕ}
    (C H C1 : Submodule F (Fin n → F)) (hH : H ≤ C) (hC1 : C1 ≤ C)
    (hdisj : H ⊓ C1 = ⊥) (hfinC : Module.finrank F C = k)
    (hfinC1 : Module.finrank F C1 = k - (t + 1)) (ht : t < k) :
    Module.finrank F H ≤ t + 1 := by
  classical
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq H C1
  rw [hdisj] at hsum
  simp only [finrank_bot, add_zero] at hsum
  have hsup : H ⊔ C1 ≤ C := sup_le hH hC1
  have hle : Module.finrank F ↥(H ⊔ C1) ≤ k := by
    have := Submodule.finrank_mono hsup
    rwa [hfinC] at this
  omega

theorem w56_span_rows_mul_le {F : Type*} [Field F] {k n : ℕ}
    (P : Matrix (Fin k) (Fin k) F) (G : Matrix (Fin k) (Fin n) F) :
    Submodule.span F (Set.range fun i => (P * G) i) ≤
      Submodule.span F (Set.range fun i => G i) := by
  classical
  apply Submodule.span_le.mpr
  rintro y ⟨i, rfl⟩
  dsimp only
  have hrow : (P * G) i = ∑ m, P i m • G m := by
    funext j
    simp [Matrix.mul_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [hrow]
  apply Submodule.sum_mem
  intro m _
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨m, rfl⟩)

theorem w56_exists_gen {F : Type*} [Field F] {k n : ℕ}
    (C : Submodule F (Fin n → F)) (hfin : Module.finrank F C = k) :
    ∃ e : Fin k → Fin n, Function.Injective e ∧
      ∃ G : Matrix (Fin k) (Fin n) F,
        C = Submodule.span F (Set.range fun i => G i) ∧
        ∀ i j, G i (e j) = if i = j then 1 else 0 := by
  classical
  set b := Module.finBasisOfFinrankEq F C hfin with hb
  set G0 : Matrix (Fin k) (Fin n) F := Matrix.of fun i j => (b i).1 j with hG0
  have hspan0 : Submodule.span F (Set.range fun i => G0 i) = C := by
    have h1 : Submodule.span F (Set.range fun i => G0 i) =
        (Submodule.span F (Set.range b)).map C.subtype := by
      rw [Submodule.map_span]
      congr 1
      ext y
      constructor
      · rintro ⟨i, rfl⟩
        exact ⟨b i, ⟨i, rfl⟩, rfl⟩
      · rintro ⟨z, ⟨i, rfl⟩, rfl⟩
        exact ⟨i, rfl⟩
    rw [h1, b.span_eq, Submodule.map_subtype_top]
  have hrank : G0.rank = k := by
    rw [Matrix.rank_eq_finrank_span_row]
    have hrow : (fun i => G0 i) = G0.row := rfl
    rw [← hrow, hspan0, hfin]
  have hfincols : Module.finrank F
      (Submodule.span F (Set.range G0.col)) = k := by
    rw [← Matrix.rank_eq_finrank_span_cols, hrank]
  obtain ⟨f0, hfmem0, hfspan0, hfind0⟩ :=
    Submodule.exists_fun_fin_finrank_span_eq F (Set.range G0.col)
  set f : Fin k → (Fin k → F) :=
    fun i => f0 (Fin.cast hfincols.symm i) with hfdef
  have hfmem : ∀ i, f i ∈ Set.range G0.col :=
    fun i => hfmem0 _
  have hfind : LinearIndependent F f :=
    hfind0.comp (Fin.cast hfincols.symm)
      (Fin.cast_injective hfincols.symm)
  have hchoice : ∀ i, ∃ j, G0.col j = f i := fun i => hfmem i
  choose e he using hchoice
  have heinj : Function.Injective e := by
    intro i j hij
    apply hfind.injective
    rw [← he i, ← he j, hij]
  set A : Matrix (Fin k) (Fin k) F := G0.submatrix id e with hA
  have hAcol : A.col = f := by
    funext j i
    have h := congrFun (he j) i
    simpa [hA, Matrix.col_apply, Matrix.submatrix] using h
  have hAunit : IsUnit A := by
    rw [← Matrix.linearIndependent_cols_iff_isUnit, hAcol]
    exact hfind
  have hAdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hAunit
  letI : Invertible A := Matrix.invertibleOfIsUnitDet A hAdet
  refine ⟨e, heinj, A⁻¹ * G0, ?_, ?_⟩
  · apply le_antisymm
    · rw [← hspan0]
      have hG0eq : G0 = A * (A⁻¹ * G0) := by
        rw [← Matrix.mul_assoc, Matrix.mul_inv_of_invertible, Matrix.one_mul]
      conv_lhs => rw [hG0eq]
      exact w56_span_rows_mul_le A (A⁻¹ * G0)
    · rw [← hspan0]
      exact w56_span_rows_mul_le A⁻¹ G0
  · intro i j
    have hsub : (A⁻¹ * G0).submatrix id e = 1 := by
      rw [Matrix.submatrix_mul (M := A⁻¹) (N := G0) (e₁ := id) (e₂ := id) (e₃ := e)]
      simp only [hA, Matrix.submatrix_id_id, Matrix.inv_mul_of_invertible]
      exact Function.bijective_id
    have h := congrFun (congrFun hsub i) j
    simpa [Matrix.submatrix, Matrix.one_apply] using h

theorem w56_minor_empty {F : Type*} [Field F] {k : ℕ}
    (M : Matrix (Fin k) (Fin k) F) : lcdMinor M ∅ = M.det := by
  classical
  unfold lcdMinor
  set e : {x // x ∉ (∅ : Finset (Fin k))} ≃ Fin k :=
    ⟨Subtype.val, fun i => ⟨i, by simp⟩, fun x => by
      ext
      rfl, fun i => rfl⟩ with he
  have h := Matrix.det_submatrix_equiv_self e M
  exact h

theorem w56_minor_univ {F : Type*} [Field F] {k : ℕ}
    (M : Matrix (Fin k) (Fin k) F) : lcdMinor M Finset.univ = 1 := by
  classical
  unfold lcdMinor
  apply Matrix.det_eq_one_of_card_eq_zero
  simp

theorem w56_exists_minor {F : Type*} [Field F] {k : ℕ}
    (M : Matrix (Fin k) (Fin k) F) :
    ∃ J : Finset (Fin k), lcdMinor M J ≠ 0 ∧
      ∀ I : Finset (Fin k), I.card < J.card → lcdMinor M I = 0 := by
  classical
  have hex : ∃ r, ∃ J : Finset (Fin k), J.card = r ∧ lcdMinor M J ≠ 0 := by
    refine ⟨k, Finset.univ, by simp, ?_⟩
    rw [w56_minor_univ]
    exact one_ne_zero
  set r := Nat.find hex with hr
  obtain ⟨J, hJcard, hJminor⟩ := Nat.find_spec hex
  refine ⟨J, hJminor, ?_⟩
  intro I hI
  by_contra h
  have hle : r ≤ I.card :=
    Nat.find_min' hex ⟨I, rfl, h⟩
  omega

theorem prove_claim_5 : Audit.A8681.claim_5 := by
  intro F _ _ hcard k n d C hparams
  classical
  obtain ⟨e, heinj, G, hC, hsys⟩ := w56_exists_gen C hparams.1
  obtain ⟨J, hJminor, hJmin⟩ := w56_exists_minor (G * G.transpose)
  by_cases hJempty : J = ∅
  · refine ⟨fun _ => 1, fun _ => one_ne_zero, ?_⟩
    have hdet : (G * G.transpose).det ≠ 0 := by
      have h := hJminor
      rw [hJempty, w56_minor_empty] at h
      exact h
    have hscaled : lcdScaled C (fun _ => 1) = C := by
      unfold lcdScaled
      have hdiag : lcdDiag (fun _ : Fin n => (1 : F)) = LinearMap.id := by
        ext c i
        simp [lcdDiag]
      rw [hdiag]
      simp
    rw [hscaled, hC]
    exact w56_lcd_span_rows G hdet
  · have hJpos : 0 < J.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hJempty)
    set t := J.card - 1 with htdef
    have ht : t < k := by
      have hle : J.card ≤ k := by
        have := Finset.card_le_univ J
        simpa using this
      omega
    have hM : ∀ I : Finset (Fin k), I.card ≤ t →
        lcdMinor (G * G.transpose) I = 0 := by
      intro I hI
      apply hJmin
      omega
    have hJcard : J.card = t + 1 := by omega
    obtain ⟨b, -, hb⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (s := ({0, 1, -1} : Finset F)) (t := Finset.univ) (by
        have h1 : ({0, 1, -1} : Finset F).card ≤ 3 := by
          have ha := Finset.card_insert_le (0 : F) ({1, -1} : Finset F)
          have hb := Finset.card_insert_le (1 : F) ({-1} : Finset F)
          simp only [Finset.card_singleton] at hb
          omega
        simp only [Finset.card_univ]
        omega)
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hb
    obtain ⟨hb0, hb1, hbneg⟩ := hb
    set a : Fin n → F := fun j => if ∃ i ∈ J, j = e i then b else 1 with ha
    refine ⟨a, ?_, ?_⟩
    · intro j
      by_cases hj : ∃ i ∈ J, j = e i
      · simp [ha, hj, hb0]
      · simp [ha, hj]
    · have haJ : ∀ j ∈ J, a (e j) ≠ 1 ∧ a (e j) ≠ -1 := by
        intro j hj
        have hex : ∃ i ∈ J, e j = e i := ⟨j, hj, rfl⟩
        simp [ha, hex, hb1, hbneg]
      have haout : ∀ j, (∀ i ∈ J, j ≠ e i) → a j = 1 ∨ a j = -1 := by
        intro j hj
        left
        have hnex : ¬ ∃ i ∈ J, j = e i := by
          rintro ⟨i, hi, h⟩
          exact hj i hi h
        simp [ha, hnex]
      exact (w56_construction e heinj G C hC hsys t ht hM J hJcard
        hJminor a haJ haout).1

theorem prove_claim_6 : Audit.A8681.claim_6 := by
  intro F _ _ hcard k n d C hparams
  obtain ⟨a, ha, hlcd⟩ := prove_claim_5 hcard C hparams
  exact ⟨lcdScaled C a, hlcd, (w56_params_scaled C a ha).mpr hparams⟩

theorem prove_claim_10 : Audit.A8681.claim_10 := by
  intro K _ _ q hcard hq k n d C hparams
  classical
  obtain ⟨e, heinj, G, hC, hsys⟩ := w56_exists_gen C hparams.1
  set conj : K → K := fun x => x ^ q with hconjdef
  obtain ⟨J, hJminor, hJmin⟩ :=
    w56_exists_minor (G * (Matrix.of fun i j => conj (G i j)).transpose)
  have hconj_mul : ∀ x y, conj (x * y) = conj x * conj y := by
    intro x y
    simp [hconjdef, mul_pow]
  have hconj_one : conj 1 = 1 := by simp [hconjdef]
  have hconj_zero : conj 0 = 0 := by
    simp [hconjdef, show q ≠ 0 by omega]
  by_cases hJempty : J = ∅
  · refine ⟨fun _ => 1, fun _ => one_ne_zero, ?_⟩
    have hdet : (G * (Matrix.of fun i j => conj (G i j)).transpose).det ≠ 0 := by
      have h := hJminor
      rw [hJempty, w56_minor_empty] at h
      exact h
    have hscaled : lcdScaled C (fun _ => 1) = C := by
      unfold lcdScaled
      have hdiag : lcdDiag (fun _ : Fin n => (1 : K)) = LinearMap.id := by
        ext c i
        simp [lcdDiag]
      rw [hdiag]
      simp
    rw [hscaled, hC]
    exact w56_herm_lcd_span_rows conj G hdet
  · have hJpos : 0 < J.card :=
      Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hJempty)
    set t := J.card - 1 with htdef
    have ht : t < k := by
      have hle : J.card ≤ k := by
        have := Finset.card_le_univ J
        simpa using this
      omega
    have hM : ∀ I : Finset (Fin k), I.card ≤ t →
        lcdMinor (G * (Matrix.of fun i j => conj (G i j)).transpose) I = 0 := by
      intro I hI
      apply hJmin
      omega
    have hJcard : J.card = t + 1 := by omega
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Kˣ)
    have horder : orderOf g = q ^ 2 - 1 := by
      have h1 : orderOf g = Nat.card Kˣ :=
        orderOf_eq_card_of_forall_mem_zpowers hg
      rw [h1]
      simp [Nat.card_eq_fintype_card, Fintype.card_units, hcard]
    set b : K := (g : K) with hbdef
    have hb0 : b ≠ 0 := Units.ne_zero g
    have hbpow : b ^ (q + 1) ≠ 1 := by
      intro h
      have hgu : g ^ (q + 1) = 1 := by
        apply Units.ext
        simp only [Units.val_pow_eq_pow_val, Units.val_one]
        rw [← hbdef]
        exact h
      have hdvd : orderOf g ∣ q + 1 :=
        (orderOf_dvd_iff_pow_eq_one).mpr hgu
      rw [horder] at hdvd
      have hle : q ^ 2 - 1 ≤ q + 1 :=
        Nat.le_of_dvd (by omega) hdvd
      have hge : 3 * q ≤ q ^ 2 := by
        rw [pow_two]
        exact Nat.mul_le_mul_right q (by omega)
      omega
    have hbnorm : b * conj b ≠ 1 := by
      have h : b * conj b = b ^ (q + 1) := by
        simp [hconjdef, pow_succ']
      rw [h]
      exact hbpow
    set a : Fin n → K := fun j => if ∃ i ∈ J, j = e i then b else 1 with ha
    refine ⟨a, ?_, ?_⟩
    · intro j
      by_cases hj : ∃ i ∈ J, j = e i
      · simp [ha, hj, hb0]
      · simp [ha, hj]
    · have haJ : ∀ j ∈ J, a (e j) * conj (a (e j)) ≠ 1 := by
        intro j hj
        have hex : ∃ i ∈ J, e j = e i := ⟨j, hj, rfl⟩
        simp only [ha, if_pos hex]
        exact hbnorm
      have haout : ∀ j, (∀ i ∈ J, j ≠ e i) → a j * conj (a j) = 1 := by
        intro j hj
        have hnex : ¬ ∃ i ∈ J, j = e i := by
          rintro ⟨i, hi, h⟩
          exact hj i hi h
        simp [ha, hnex, hconj_one]
      exact (w56_herm_construction conj hconj_mul hconj_one hconj_zero
        e heinj G C hC hsys t ht hM J hJcard hJminor a haJ haout).1

theorem prove_claim_11 : Audit.A8681.claim_11 := by
  intro K _ _ q hcard hq k n d C hparams
  obtain ⟨a, ha, hlcd⟩ := prove_claim_10 hcard hq C hparams
  exact ⟨lcdScaled C a, hlcd, (w56_params_scaled C a ha).mpr hparams⟩

theorem w56_alpha_eq {F : Type*} [Field F]
    (good : ∀ {n : ℕ}, Submodule F (Fin n → F) → Prop)
    (h : ∀ {k n d : ℕ} (C : Submodule F (Fin n → F)), lcdParams C k d →
      ∃ C' : Submodule F (Fin n → F), good C' ∧ lcdParams C' k d)
    (δ : ℝ) : lcdAlpha (F := F) good δ = lcdAlpha (F := F) lcdGoodLin δ := by
  classical
  unfold lcdAlpha
  congr 1
  ext R
  constructor
  · rintro ⟨hR, n, k, d, C, hC, hn, hd, hk⟩
    refine ⟨hR, n, k, d, C, fun i => ⟨(hC i).1, trivial⟩, hn, hd, hk⟩
  · rintro ⟨hR, n, k, d, C, hC, hn, hd, hk⟩
    have hchoice : ∀ i, ∃ C' : Submodule F (Fin (n i) → F),
        good C' ∧ lcdParams C' (k i) (d i) :=
      fun i => h (C i) (hC i).1
    choose C' hC' using hchoice
    exact ⟨hR, n, k, d, C', fun i => ⟨(hC' i).2, (hC' i).1⟩, hn, hd, hk⟩

theorem w56_inner_append {F : Type*} [Field F] {n t : ℕ}
    (x x' : Fin n → F) (y y' : Fin t → F) :
    ∑ i, Fin.append x y i * Fin.append x' y' i =
      ∑ i, x i * x' i + ∑ i, y i * y' i := by
  classical
  rw [Fin.sum_univ_add]
  congr 1
  · exact Finset.sum_congr rfl fun i _ => by
      rw [Fin.append_left, Fin.append_left]
  · exact Finset.sum_congr rfl fun i _ => by
      rw [Fin.append_right, Fin.append_right]

end Sub.S9307
