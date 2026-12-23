import Mathlib
import Audit.A2694

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9405

open Audit.A2694

lemma w583_forall_two {P : Fin 2 → Prop} : (∀ j, P j) ↔ P 0 ∧ P 1 := by
  constructor
  · intro h
    exact ⟨h 0, h 1⟩
  · rintro ⟨h0, h1⟩ j
    fin_cases j
    · exact h0
    · exact h1

lemma w583_forall_three {P : Fin 3 → Prop} :
    (∀ j, P j) ↔ P 0 ∧ P 1 ∧ P 2 := by
  constructor
  · intro h
    exact ⟨h 0, h 1, h 2⟩
  · rintro ⟨h0, h1, h2⟩ j
    fin_cases j
    · exact h0
    · exact h1
    · exact h2

lemma w583_eq_of_close {T : Set (VecR 3)} (hT : tiles T)
    {a b : VecR 3} (ha : a ∈ T) (hb : b ∈ T)
    (hclose : ∀ j, |a j - b j| < 1) : a = b := by
  obtain ⟨t, ht, huniq⟩ := hT (fun j => max (a j) (b j))
  have hboxa : (fun j => max (a j) (b j)) ∈ boxAt a := by
    intro j
    have h1 : b j < a j + 1 := by
      have h2 := abs_lt.mp (hclose j)
      linarith
    exact ⟨le_max_left _ _, max_lt (by linarith) h1⟩
  have hboxb : (fun j => max (a j) (b j)) ∈ boxAt b := by
    intro j
    have h1 : a j < b j + 1 := by
      have h2 := abs_lt.mp (hclose j)
      linarith
    exact ⟨le_max_right _ _, max_lt h1 (by linarith)⟩
  have ea : a = t := huniq a ⟨ha, hboxa⟩
  have eb : b = t := huniq b ⟨hb, hboxb⟩
  rw [ea, eb]

lemma w583_bounds {T : Set (VecR 3)} (hT : tiles T) (hsub : drawn3 ⊆ T)
    {ε : ℝ} (hε0 : 0 < ε) (hε : ε < 1 / 10) :
    ∃ t ∈ T, 1 ≤ t 0 ∧ t 0 ≤ 1 + ε ∧ 3 / 5 - ε < t 1 ∧ t 1 ≤ 3 / 5 ∧
      2 ≤ t 2 ∧ t 2 ≤ 2 + ε := by
  have hD0 : ![0, 1, 3 / 2] ∈ T := hsub (by simp [drawn3])
  have hD2 : ![1, 1, 1] ∈ T := hsub (by simp [drawn3])
  have hD3 : ![1, 8 / 5, 2] ∈ T := hsub (by simp [drawn3])
  obtain ⟨t, ⟨htT, hbox⟩, -⟩ := hT ![1 + ε, 8 / 5 - ε, 2 + ε]
  have c0 := hbox 0
  have c1 := hbox 1
  have c2 := hbox 2
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons] at c0 c1 c2
  have ht1 : t 1 ≤ 3 / 5 := by
    by_contra hcon
    push_neg at hcon
    have heq : t = ![1, 8 / 5, 2] := by
      apply w583_eq_of_close hT htT hD3
      rw [w583_forall_three]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
        Matrix.cons_val_two, Matrix.tail_cons]
      refine ⟨?_, ?_, ?_⟩ <;> rw [abs_lt] <;> constructor <;> linarith [c0.1, c0.2, c1.1, c1.2, c2.1, c2.2]
    have hcoord := congrFun heq 1
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at hcoord
    linarith [c1.1]
  have ht2 : 2 ≤ t 2 := by
    by_contra hcon
    push_neg at hcon
    have heq : t = ![1, 1, 1] := by
      apply w583_eq_of_close hT htT hD2
      rw [w583_forall_three]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
        Matrix.cons_val_two, Matrix.tail_cons]
      refine ⟨?_, ?_, ?_⟩ <;> rw [abs_lt] <;> constructor <;> linarith [c0.1, c0.2, c1.1, c1.2, c2.1, c2.2]
    have hcoord := congrFun heq 2
    simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.cons_val_one,
      Matrix.head_cons] at hcoord
    linarith [c2.2]
  have ht0 : 1 ≤ t 0 := by
    by_contra hcon
    push_neg at hcon
    have heq : t = ![0, 1, 3 / 2] := by
      apply w583_eq_of_close hT htT hD0
      rw [w583_forall_three]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
        Matrix.cons_val_two, Matrix.tail_cons]
      refine ⟨?_, ?_, ?_⟩ <;> rw [abs_lt] <;> constructor <;> linarith [c0.1, c0.2, c1.1, c1.2, c2.1, c2.2]
    have hcoord := congrFun heq 0
    simp only [Matrix.cons_val_zero] at hcoord
    linarith [c0.2]
  exact ⟨t, htT, ht0, c0.1, by linarith [c1.2], ht1, ht2, c2.1⟩

theorem prove_claim_23 : claim_23 := by
  refine ⟨?_, ?_, ?_⟩
  · intro f _ _ _ _
    constructor
    · intro x
      set i : ℤ := ⌊x 0⌋ with hi
      set j : ℤ := ⌊x 1 - f i⌋ with hj
      refine ⟨![(i : ℝ), f i + (j : ℝ)], ⟨⟨i, j, rfl⟩, ?_⟩, ?_⟩
      · show ∀ k, ![((i : ℝ)), f i + (j : ℝ)] k ≤ x k ∧ x k < ![((i : ℝ)), f i + (j : ℝ)] k + 1
        rw [w583_forall_two]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
        have h1 : (j : ℝ) ≤ x 1 - f i := Int.floor_le _
        have h2 : x 1 - f i < (j : ℝ) + 1 := Int.lt_floor_add_one _
        exact ⟨⟨Int.floor_le _, Int.lt_floor_add_one _⟩,
          ⟨by linarith, by linarith⟩⟩
      · rintro t' ⟨⟨a, b, rfl⟩, hbox⟩
        have h0 := hbox 0
        have h1 := hbox 1
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at h0 h1
        have hai : a = i := by
          rw [hi]
          exact (Int.floor_eq_iff.mpr ⟨h0.1, h0.2⟩).symm
        subst hai
        have hbj : b = j := by
          rw [hj]
          apply Eq.symm
          rw [Int.floor_eq_iff]
          constructor <;> linarith [h1.1, h1.2]
        subst hbj
        rfl
    · intro i j _ _ _ _
      refine ⟨![(i : ℝ), f i + (j : ℝ)], ⟨i, j, rfl⟩, rfl, ?_, ?_⟩
      · refine ⟨i, j - 1, ?_⟩
        funext k
        fin_cases k <;> simp [delta] <;> push_cast <;> ring
      · refine ⟨1, ?_, ?_⟩
        · simp [delta]
        · intro k hk
          fin_cases k
          · simp [delta]
          · exact absurd rfl hk
  · intro u hu v hv huv
    simp only [drawn3, Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first
        | exact absurd rfl huv
        | (apply (prove_claim_2 3 (by norm_num) _ _).mpr
           refine ⟨0, ?_⟩
           norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
             Matrix.cons_val_two, Matrix.tail_cons]
           done)
        | (apply (prove_claim_2 3 (by norm_num) _ _).mpr
           refine ⟨1, ?_⟩
           norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
             Matrix.cons_val_two, Matrix.tail_cons]
           done)
        | (apply (prove_claim_2 3 (by norm_num) _ _).mpr
           refine ⟨2, ?_⟩
           norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
             Matrix.cons_val_two, Matrix.tail_cons]
           done)
  · intro T hT hsub
    have hD3 : ![1, 8 / 5, 2] ∈ T := hsub (by simp [drawn3])
    obtain ⟨t, htT, ht0lo, ht0hi, ht1lo, ht1hi, ht2lo, ht2hi⟩ :=
      w583_bounds hT hsub (ε := 1 / 20) (by norm_num) (by norm_num)
    have hclose_ts : ∀ s : VecR 3, 1 ≤ s 0 → s 0 ≤ 21 / 20 →
        11 / 20 < s 1 → s 1 ≤ 3 / 5 → 2 ≤ s 2 → s 2 ≤ 41 / 20 →
        ∀ j, |t j - s j| < 1 := by
      intro s hs0lo hs0hi hs1lo hs1hi hs2lo hs2hi
      rw [w583_forall_three]
      refine ⟨?_, ?_, ?_⟩ <;> rw [abs_lt] <;> constructor <;> linarith
    have ht0 : t 0 = 1 := by
      apply le_antisymm _ ht0lo
      by_contra hcon
      push_neg at hcon
      set ε : ℝ := min (1 / 20) ((t 0 - 1) / 2) with hεdef
      have hε0 : 0 < ε := lt_min (by norm_num) (by linarith)
      have hε1 : ε < 1 / 10 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
      have hε2 : ε ≤ (t 0 - 1) / 2 := min_le_right _ _
      obtain ⟨s, hsT, hs0lo, hs0hi, hs1lo, hs1hi, hs2lo, hs2hi⟩ :=
        w583_bounds hT hsub hε0 hε1
      have heq : t = s := w583_eq_of_close hT htT hsT
        (hclose_ts s hs0lo (by linarith) (by linarith) hs1hi hs2lo (by linarith))
      have hcoord := congrFun heq 0
      linarith
    have ht1 : t 1 = 3 / 5 := by
      apply le_antisymm ht1hi
      by_contra hcon
      push_neg at hcon
      set ε : ℝ := min (1 / 20) ((3 / 5 - t 1) / 2) with hεdef
      have hε0 : 0 < ε := lt_min (by norm_num) (by linarith)
      have hε1 : ε < 1 / 10 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
      have hε2 : ε ≤ (3 / 5 - t 1) / 2 := min_le_right _ _
      obtain ⟨s, hsT, hs0lo, hs0hi, hs1lo, hs1hi, hs2lo, hs2hi⟩ :=
        w583_bounds hT hsub hε0 hε1
      have heq : t = s := w583_eq_of_close hT htT hsT
        (hclose_ts s hs0lo (by linarith) (by linarith) hs1hi hs2lo (by linarith))
      have hcoord := congrFun heq 1
      linarith
    have ht2 : t 2 = 2 := by
      apply le_antisymm _ ht2lo
      by_contra hcon
      push_neg at hcon
      set ε : ℝ := min (1 / 20) ((t 2 - 2) / 2) with hεdef
      have hε0 : 0 < ε := lt_min (by norm_num) (by linarith)
      have hε1 : ε < 1 / 10 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
      have hε2 : ε ≤ (t 2 - 2) / 2 := min_le_right _ _
      obtain ⟨s, hsT, hs0lo, hs0hi, hs1lo, hs1hi, hs2lo, hs2hi⟩ :=
        w583_bounds hT hsub hε0 hε1
      have heq : t = s := w583_eq_of_close hT htT hsT
        (hclose_ts s hs0lo (by linarith) (by linarith) hs1hi hs2lo (by linarith))
      have hcoord := congrFun heq 2
      linarith
    have ht_eq : t = ![1, 3 / 5, 2] := by
      funext j
      fin_cases j
      · simpa using ht0
      · simpa using ht1
      · simpa using ht2
    refine ⟨![1, 8 / 5, 2], hD3, t, htT, ?_⟩
    rw [ht_eq]
    constructor
    · refine ⟨1, ?_, ?_⟩
      · norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
          Matrix.cons_val_two, Matrix.tail_cons]
      · intro k hk
        fin_cases k
        · norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
            Matrix.cons_val_two, Matrix.tail_cons]
        · exact absurd rfl hk
        · norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
            Matrix.cons_val_two, Matrix.tail_cons]
    · refine Or.inl ⟨rfl, ?_⟩
      funext k
      fin_cases k <;> simp [delta] <;> norm_num

end Sub.S9405
