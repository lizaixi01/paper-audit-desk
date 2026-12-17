import Mathlib
import Audit.A5820
import Audit.A5820s2

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S5980

open Matrix

private def symmMat (m : ℕ) : Submodule ℝ (Matrix (Fin m) (Fin m) ℝ) where
  carrier := {M | M.transpose = M}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy
    change (x + y).transpose = x + y
    rw [Matrix.transpose_add, hx, hy]
  smul_mem' := by
    intro c x hx
    change (c • x).transpose = c • x
    rw [Matrix.transpose_smul, hx]

private def symmEquiv (m : ℕ) :
    symmMat m ≃ₗ[ℝ] ({p : Fin m × Fin m // p.1 ≤ p.2} → ℝ) where
  toFun M p := M.1 p.1.1 p.1.2
  invFun f :=
    ⟨Matrix.of (fun i j =>
        if h : i ≤ j then f ⟨(i, j), h⟩ else f ⟨(j, i), le_of_not_ge h⟩),
      by
        ext i j
        simp only [Matrix.transpose_apply, Matrix.of_apply]
        by_cases h1 : i ≤ j
        · by_cases h2 : j ≤ i
          · have hij : i = j := le_antisymm h1 h2
            subst hij; simp
          · simp [h1, h2]
        · have h2 : j ≤ i := le_of_not_ge h1
          simp [h1, h2]⟩
  map_add' _ _ := by funext _; rfl
  map_smul' _ _ := by funext _; rfl
  left_inv M := by
    ext i j
    change (if h : i ≤ j then M.1 i j else M.1 j i) = M.1 i j
    by_cases h : i ≤ j
    · simp [h]
    · simp only [h, ↓reduceDIte]
      have hsymm : M.1.transpose = M.1 := M.2
      exact congr_fun (congr_fun hsymm i) j
  right_inv f := by
    funext ⟨⟨i, j⟩, hij⟩
    simp [hij]

private lemma card_upper_tri : ∀ m : ℕ,
    Fintype.card {p : Fin m × Fin m // p.1 ≤ p.2} = m * (m + 1) / 2
  | 0 => by simp
  | m + 1 => by
    have hsplit : Fintype.card {p : Fin (m + 1) × Fin (m + 1) // p.1 ≤ p.2} =
        Fintype.card {p : Fin m × Fin m // p.1 ≤ p.2} + (m + 1) := by
      have h : Fintype.card {p : Fin (m + 1) × Fin (m + 1) // p.1 ≤ p.2} =
          Fintype.card ({p : Fin m × Fin m // p.1 ≤ p.2} ⊕ Fin (m + 1)) := by
        apply Fintype.card_congr
        refine
          { toFun := fun ⟨⟨i, j⟩, hij⟩ =>
              if hj : j.val < m then
                Sum.inl ⟨(⟨i.val, lt_of_le_of_lt hij hj⟩, ⟨j.val, hj⟩), hij⟩
              else
                Sum.inr i
            invFun := fun s =>
              match s with
              | Sum.inl ⟨⟨i, j⟩, hij⟩ => ⟨(i.castSucc, j.castSucc), hij⟩
              | Sum.inr i => ⟨(i, Fin.last m), Fin.le_last i⟩
            left_inv := by
              rintro ⟨⟨i, j⟩, hij⟩
              by_cases hj : j.val < m
              · simp [hj, Fin.castSucc]
              · have hjm : j = Fin.last m := by
                  ext
                  have := j.isLt
                  simp only [Fin.val_last]
                  omega
                subst hjm
                simp
            right_inv := by
              rintro (⟨⟨i, j⟩, hij⟩ | i)
              · simp [j.isLt]
              · simp }
      rw [h, Fintype.card_sum, Fintype.card_fin]
    rw [hsplit, card_upper_tri m]
    have hmul : (m + 1) * (m + 2) = m * (m + 1) + 2 * (m + 1) := by ring
    rw [hmul, Nat.add_mul_div_left _ _ (by norm_num : 0 < 2)]

private lemma finrank_tracelessSymm (m : ℕ) (hm : 0 < m) :
    Module.finrank ℝ (Audit.A5820.tracelessSymm m) = Audit.A5820.grassmannDim m := by
  let trLin : symmMat m →ₗ[ℝ] ℝ :=
    { toFun := fun M => Matrix.trace M.1
      map_add' := fun M N => Matrix.trace_add M.1 N.1
      map_smul' := fun c M => Matrix.trace_smul c M.1 }
  have hkerEquiv : Audit.A5820.tracelessSymm m ≃ₗ[ℝ] LinearMap.ker trLin :=
    { toFun := fun M => ⟨⟨M.1, M.2.1⟩, M.2.2⟩
      invFun := fun M => ⟨M.1.1, ⟨M.1.2, M.2⟩⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hsurj : Function.Surjective trLin := by
    intro c
    have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm)
    have hmem : ((c / (m : ℝ)) • (1 : Matrix (Fin m) (Fin m) ℝ)) ∈ symmMat m := by
      change ((c / (m : ℝ)) • (1 : Matrix (Fin m) (Fin m) ℝ)).transpose = _
      rw [Matrix.transpose_smul, Matrix.transpose_one]
    refine ⟨⟨(c / (m : ℝ)) • (1 : Matrix (Fin m) (Fin m) ℝ), hmem⟩, ?_⟩
    change Matrix.trace ((c / (m : ℝ)) • (1 : Matrix (Fin m) (Fin m) ℝ)) = c
    rw [Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
    field_simp
  have hrange : LinearMap.range trLin = ⊤ := LinearMap.range_eq_top.mpr hsurj
  have hdim_symm : Module.finrank ℝ (symmMat m) = m * (m + 1) / 2 := by
    rw [LinearEquiv.finrank_eq (symmEquiv m), Module.finrank_pi, card_upper_tri m]
  have hrn := LinearMap.finrank_range_add_finrank_ker trLin
  rw [hrange, finrank_top, Module.finrank_self, hdim_symm] at hrn
  rw [LinearEquiv.finrank_eq hkerEquiv]
  change Module.finrank ℝ (LinearMap.ker trLin) = m * (m + 1) / 2 - 1
  omega

private lemma isOrthProj_iff (m n : ℕ) (P : Matrix (Fin m) (Fin m) ℝ) :
    ((∀ i j, P i j = P j i) ∧
     (∀ i j, ∑ k : Fin m, P i k * P k j = P i j) ∧
     (∑ i : Fin m, P i i = (n : ℝ))) ↔
    (Matrix.transpose P = P ∧ P * P = P ∧ Matrix.trace P = (n : ℝ)) := by
  constructor
  · rintro ⟨hs, hi, ht⟩
    refine ⟨?_, ?_, ?_⟩
    · ext i j; exact hs j i
    · ext i j; simpa [Matrix.mul_apply] using hi i j
    · simpa [Matrix.trace] using ht
  · rintro ⟨hs, hi, ht⟩
    refine ⟨?_, ?_, ?_⟩
    · intro i j; exact congr_fun (congr_fun hs j) i
    · intro i j; simpa [Matrix.mul_apply] using congr_fun (congr_fun hi i) j
    · simpa [Matrix.trace] using ht

private lemma frobSq_nonneg {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) :
    0 ≤ Audit.A5820.frobSq M := by
  apply Finset.sum_nonneg
  intro i _
  apply Finset.sum_nonneg
  intro j _
  exact sq_nonneg _

private lemma detraced_apply (m n : ℕ) (P : Matrix (Fin m) (Fin m) ℝ) (i j : Fin m) :
    Audit.A5820.detraced m n P i j = P i j - if i = j then (n : ℝ) / (m : ℝ) else 0 := by
  by_cases h : i = j <;> simp [Audit.A5820.detraced, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, h]

private lemma frobSq_detraced_eq (m n : ℕ) (P : Matrix (Fin m) (Fin m) ℝ) :
    Audit.A5820.frobSq (Audit.A5820.detraced m n P) =
      ∑ i : Fin m, ∑ j : Fin m, (P i j - if i = j then (n : ℝ) / (m : ℝ) else 0) ^ 2 := by
  unfold Audit.A5820.frobSq
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  rw [detraced_apply]

private lemma trace_detraced_eq (m n : ℕ) (P : Matrix (Fin m) (Fin m) ℝ) :
    Matrix.trace (Audit.A5820.detraced m n P) =
      ∑ i : Fin m, (P i i - if i = i then (n : ℝ) / (m : ℝ) else 0) := by
  simp [Matrix.trace, Matrix.diag_apply, Audit.A5820.detraced,
    Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply]

private lemma chordal_eq (m n : ℕ) (P Q : Matrix (Fin m) (Fin m) ℝ) :
    (n : ℝ) - Matrix.trace (P * Q) = (n : ℝ) - ∑ i : Fin m, ∑ j : Fin m, P i j * Q j i := by
  simp [Matrix.trace, Matrix.mul_apply]

private lemma frobSq_sub_eq (m : ℕ) (P Q : Matrix (Fin m) (Fin m) ℝ) :
    Audit.A5820.frobSq (P - Q) = ∑ i : Fin m, ∑ j : Fin m, (P i j - Q i j) ^ 2 := by
  simp [Audit.A5820.frobSq, Matrix.sub_apply]

theorem solution : Audit.A5820.claim_2 ↔ Audit.A5820s2.claim_1 := by
  constructor
  · intro h m n hm hn hnm
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro P hP
      let Pm : Matrix (Fin m) (Fin m) ℝ := P
      have hP' := (isOrthProj_iff m n Pm).mp hP
      have hm_res := h m n hm hn hnm Pm Pm hP'.1 hP'.2.1 hP'.2.2 hP'.1 hP'.2.1 hP'.2.2
      refine ⟨?_, ?_, ?_⟩
      · intro i j
        have h1 : Audit.A5820.detraced m n Pm i j = Audit.A5820.detraced m n Pm j i :=
          congr_fun (congr_fun hm_res.1.1 j) i
        rw [detraced_apply m n Pm i j, detraced_apply m n Pm j i] at h1
        exact h1
      · have htr : Matrix.trace (Audit.A5820.detraced m n Pm) = 0 := hm_res.1.2
        rw [trace_detraced_eq m n Pm] at htr
        exact htr
      · have hrad : Audit.A5820.frobSq (Audit.A5820.detraced m n Pm) =
            ((n : ℝ) * ((m : ℝ) - n)) / n := hm_res.2.2.2.2.2
        rw [frobSq_detraced_eq m n Pm] at hrad
        exact congr_arg Real.sqrt hrad
    · intro P Q hP hQ
      let Pm : Matrix (Fin m) (Fin m) ℝ := P
      let Qm : Matrix (Fin m) (Fin m) ℝ := Q
      have hP' := (isOrthProj_iff m n Pm).mp hP
      have hQ' := (isOrthProj_iff m n Qm).mp hQ
      have hm_res := h m n hm hn hnm Pm Qm hP'.1 hP'.2.1 hP'.2.2 hQ'.1 hQ'.2.1 hQ'.2.2
      have hdist : Real.sqrt ((n : ℝ) - Matrix.trace (Pm * Qm)) =
          (1 / Real.sqrt 2) * Real.sqrt (Audit.A5820.frobSq (Pm - Qm)) :=
        hm_res.2.2.2.2.1
      rw [chordal_eq m n Pm Qm, frobSq_sub_eq m Pm Qm] at hdist
      exact hdist
    · intro P Q hP hQ hdeq
      let Pm : Matrix (Fin m) (Fin m) ℝ := P
      let Qm : Matrix (Fin m) (Fin m) ℝ := Q
      have hP' := (isOrthProj_iff m n Pm).mp hP
      have hQ' := (isOrthProj_iff m n Qm).mp hQ
      have hm_res := h m n hm hn hnm Pm Qm hP'.1 hP'.2.1 hP'.2.2 hQ'.1 hQ'.2.1 hQ'.2.2
      apply hm_res.2.2.2.1
      ext i j
      rw [detraced_apply m n Pm i j, detraced_apply m n Qm i j]
      exact congr_fun (congr_fun hdeq i) j
    · rw [Nat.choose_two_right, Nat.add_sub_cancel, mul_comm]
  · intro h m n hm hn hnm P Q hPs hPi hPt hQs hQi hQt
    have hP := (isOrthProj_iff m n P).mpr ⟨hPs, hPi, hPt⟩
    have hQ := (isOrthProj_iff m n Q).mpr ⟨hQs, hQi, hQt⟩
    obtain ⟨h1, h2, h3, _⟩ := h m n hm hn hnm
    have hp := h1 P hP
    have hq := h1 Q hQ
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · refine ⟨?_, ?_⟩
      · ext i j
        change Audit.A5820.detraced m n P j i = Audit.A5820.detraced m n P i j
        rw [detraced_apply, detraced_apply]
        exact hp.1 j i
      · rw [trace_detraced_eq]
        exact hp.2.1
    · refine ⟨?_, ?_⟩
      · ext i j
        change Audit.A5820.detraced m n Q j i = Audit.A5820.detraced m n Q i j
        rw [detraced_apply, detraced_apply]
        exact hq.1 j i
      · rw [trace_detraced_eq]
        exact hq.2.1
    · exact finrank_tracelessSymm m hm
    · intro hdeq
      apply h3 P Q hP hQ
      funext i j
      have := congr_fun (congr_fun hdeq i) j
      rw [detraced_apply, detraced_apply] at this
      exact this
    · have hdist := h2 P Q hP hQ
      rw [chordal_eq, frobSq_sub_eq]
      exact hdist
    · have hrad : Real.sqrt (Audit.A5820.frobSq (Audit.A5820.detraced m n P)) =
          Real.sqrt ((n : ℝ) * ((m : ℝ) - n) / n) := by
        rw [frobSq_detraced_eq]
        exact hp.2.2
      have hsq := congr_arg (· ^ 2) hrad
      have hrnn : 0 ≤ (n : ℝ) * ((m : ℝ) - n) / n := by
        have hmn : (n : ℝ) ≤ (m : ℝ) := by exact_mod_cast hnm
        exact div_nonneg (mul_nonneg (Nat.cast_nonneg n) (by linarith)) (Nat.cast_nonneg n)
      rwa [Real.sq_sqrt (frobSq_nonneg _), Real.sq_sqrt hrnn] at hsq

end Sub.S5980
