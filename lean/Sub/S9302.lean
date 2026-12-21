import Mathlib
import Audit.A8662

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9302

open Audit.A8662

def w65_dot {K : Type} [Field K] {m : ℕ} (u v : Fin m -> K) : K :=
  ∑ x, u x * v x

theorem w65_dot_comm {K : Type} [Field K] {m : ℕ} (u v : Fin m -> K) :
    w65_dot u v = w65_dot v u := by
  unfold w65_dot
  apply Finset.sum_congr rfl
  intro x _
  rw [mul_comm]

theorem w65_dot_add_left {K : Type} [Field K] {m : ℕ}
    (u v w : Fin m -> K) :
    w65_dot (u + v) w = w65_dot u w + w65_dot v w := by
  unfold w65_dot
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  simp [Pi.add_apply, add_mul]

theorem w65_dot_smul_left {K : Type} [Field K] {m : ℕ}
    (c : K) (u w : Fin m -> K) :
    w65_dot (c • u) w = c * w65_dot u w := by
  unfold w65_dot
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  simp [Pi.smul_apply, smul_eq_mul, mul_assoc]

theorem w65_dot_add_right {K : Type} [Field K] {m : ℕ}
    (u v w : Fin m -> K) :
    w65_dot u (v + w) = w65_dot u v + w65_dot u w := by
  unfold w65_dot
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  simp [Pi.add_apply, mul_add]

theorem w65_dot_smul_right {K : Type} [Field K] {m : ℕ}
    (c : K) (u w : Fin m -> K) :
    w65_dot u (c • w) = c * w65_dot u w := by
  unfold w65_dot
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

theorem w65_dot_sum_left {K : Type} [Field K] {m : ℕ} {ι : Type} [DecidableEq ι]
    (s : Finset ι) (g : ι -> K) (v : ι -> (Fin m -> K))
    (w : Fin m -> K) :
    w65_dot (∑ i ∈ s, g i • v i) w = ∑ i ∈ s, g i * w65_dot (v i) w := by
  induction s using Finset.induction with
  | empty => simp [w65_dot]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, w65_dot_add_left,
      w65_dot_smul_left, ih]

theorem w65_dot_zero_left {K : Type} [Field K] {m : ℕ} (w : Fin m -> K) :
    w65_dot 0 w = 0 := by
  simp [w65_dot]

-- Characteristic vectors over a general field, for a finite universe.
def w65_char {α : Type} [Fintype α] [DecidableEq α] (K : Type) [CommRing K]
    (B : Finset α) : α -> K :=
  fun x => if x ∈ B then 1 else 0

theorem w65_char_apply {α : Type} [Fintype α] [DecidableEq α] (K : Type) [CommRing K]
    (B : Finset α) (x : α) :
    w65_char K B x = if x ∈ B then 1 else 0 := rfl

theorem w65_dot_char {n ell : ℕ} [Fact (Nat.Prime ell)]
    (B C : Finset (Fin n)) :
    w65_dot (w65_char (ZMod ell) B) (w65_char (ZMod ell) C) =
      ((B ∩ C).card : ZMod ell) := by
  unfold w65_dot
  have hterm : ∀ x : Fin n,
      w65_char (ZMod ell) B x * w65_char (ZMod ell) C x =
        if x ∈ B ∩ C then 1 else 0 := by
    intro x
    by_cases hxB : x ∈ B <;> by_cases hxC : x ∈ C <;>
      simp [w65_char_apply, hxB, hxC]
  rw [Finset.sum_congr rfl (fun x _ => hterm x)]
  have hfil : Finset.univ.filter (fun x : Fin n => x ∈ B ∩ C) = B ∩ C := by
    ext x
    simp
  rw [Finset.sum_boole, hfil]

theorem w65_cast_eq_zero_of_mod {ell m : ℕ} (h : m % ell = 0) :
    ((m : ZMod ell) = 0) := by
  rw [ZMod.natCast_eq_zero_iff]
  exact Nat.dvd_of_mod_eq_zero h

theorem w65_cast_ne_zero_of_mod {ell m : ℕ} (h : m % ell ≠ 0) :
    ((m : ZMod ell) ≠ 0) := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  intro hdvd
  exact h (Nat.mod_eq_zero_of_dvd hdvd)

theorem w65_card_le_of_indep {K : Type} [Field K] {m : ℕ}
    {ι : Type} [Fintype ι] {v : ι -> (Fin m -> K)}
    (hv : LinearIndependent K v) : Fintype.card ι ≤ m := by
  have h := hv.fintype_card_le_finrank
  rwa [Module.finrank_pi, Fintype.card_fin] at h

theorem w65_oddtown_le {ell n : ℕ} [Fact (Nat.Prime ell)]
    {A : Finset (Finset (Fin n))}
    (hself : ∀ B ∈ A, B.card % ell ≠ 0)
    (hpair : ∀ B ∈ A, ∀ C ∈ A, B ≠ C -> (B ∩ C).card % ell = 0) :
    A.card ≤ n := by
  classical
  have hindep : LinearIndependent (ZMod ell)
      (fun B : A => w65_char (ZMod ell) B.val) := by
    rw [linearIndependent_iff']
    intro s g hg C hC
    have hdot := congrArg
      (fun u => w65_dot u (w65_char (ZMod ell) C.val)) hg
    simp only [w65_dot_sum_left, w65_dot_zero_left] at hdot
    have hterm : ∀ B : A, w65_dot (w65_char (ZMod ell) B.val)
        (w65_char (ZMod ell) C.val) = ((B.val ∩ C.val).card : ZMod ell) :=
      fun B => w65_dot_char B.val C.val
    rw [Finset.sum_congr rfl (fun B _ => by rw [hterm B])] at hdot
    have hsingle : ∑ B ∈ s, g B * ((B.val ∩ C.val).card : ZMod ell) =
        g C * ((C.val ∩ C.val).card : ZMod ell) := by
      apply Finset.sum_eq_single C
      · intro B _ hBC
        have hne : B.val ≠ C.val := fun h => hBC (Subtype.ext h)
        rw [w65_cast_eq_zero_of_mod
          (hpair B.val B.property C.val C.property hne), mul_zero]
      · intro hCnot
        exact absurd hC hCnot
    rw [hsingle, Finset.inter_self] at hdot
    rcases mul_eq_zero.mp hdot with h | h
    · exact h
    · exact absurd h (w65_cast_ne_zero_of_mod (hself C.val C.property))
  have hcard := w65_card_le_of_indep hindep
  rwa [Fintype.card_coe] at hcard

theorem w65_dot_total_eq_zero {K : Type} [Field K] {m : ℕ}
    {ι : Type} [Fintype ι] [DecidableEq ι]
    {fam : ι -> (Fin m -> K)} {l : Finsupp ι K}
    (hl : Finsupp.linearCombination K fam l = 0)
    (test : Fin m -> K) :
    ∑ i, l i * w65_dot (fam i) test = 0 := by
  classical
  have hl2 : ∑ i ∈ l.support, l i • fam i = 0 := by
    rw [Finsupp.linearCombination_apply] at hl
    exact hl
  have h1 : w65_dot (∑ i ∈ l.support, l i • fam i) test = 0 := by
    rw [hl2]
    exact w65_dot_zero_left test
  rw [w65_dot_sum_left] at h1
  rw [← h1]
  symm
  apply Finset.sum_subset (Finset.subset_univ l.support)
  intro i _ hi
  rw [Finsupp.notMem_support_iff.mp hi, zero_mul]

theorem w65_total_eq_zero_sum {K : Type} [Field K] {m : ℕ}
    {ι : Type} [Fintype ι] [DecidableEq ι]
    {fam : ι -> (Fin m -> K)} {l : Finsupp ι K}
    (hl : Finsupp.linearCombination K fam l = 0) :
    ∑ i, l i • fam i = 0 := by
  classical
  have hl2 : ∑ i ∈ l.support, l i • fam i = 0 := by
    rw [Finsupp.linearCombination_apply] at hl
    exact hl
  rw [← hl2]
  symm
  apply Finset.sum_subset (Finset.subset_univ l.support)
  intro i _ hi
  rw [Finsupp.notMem_support_iff.mp hi, zero_smul]

theorem w65_indep_aug_case1 {K : Type} [Field K] {m : ℕ}
    {ι : Type} [Fintype ι] [DecidableEq ι]
    {a : ι -> (Fin m -> K)} {u v : Fin m -> K}
    (ha_diag : ∀ i, w65_dot (a i) (a i) ≠ 0)
    (ha_off : ∀ i j, i ≠ j -> w65_dot (a i) (a j) = 0)
    (huv_a : ∀ i, w65_dot (u + v) (a i) = 0)
    (huv_uv : w65_dot (u + v) (u + v) = 0)
    (huv_u : w65_dot (u + v) u ≠ 0)
    (huv_ne : u + v ≠ 0) :
    LinearIndependent K
      (Sum.elim a (fun j : Fin 2 => if j = 0 then u else v)) := by
  classical
  rw [linearIndependent_iff]
  intro l hl
  set fam := Sum.elim a (fun j : Fin 2 => if j = 0 then u else v)
    with hfam
  have hsplit_dot : ∀ test : Fin m -> K,
      (∑ x, l x * w65_dot (fam x) test) =
        (∑ i, l (Sum.inl i) * w65_dot (a i) test) +
          (l (Sum.inr 0) * w65_dot u test +
            l (Sum.inr 1) * w65_dot v test) := by
    intro test
    rw [Fintype.sum_sum_type]
    congr 1
    rw [Fin.sum_univ_two]
    simp [hfam]
  have hβ : l (Sum.inr 0) = l (Sum.inr 1) := by
    have h := w65_dot_total_eq_zero hl (u + v)
    rw [hsplit_dot] at h
    have hsum0 : (∑ i, l (Sum.inl i) * w65_dot (a i) (u + v)) = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      rw [w65_dot_comm, huv_a i, mul_zero]
    rw [hsum0, zero_add] at h
    have hdu : w65_dot u (u + v) = w65_dot (u + v) u :=
      w65_dot_comm u (u + v)
    have hdv : w65_dot v (u + v) = - w65_dot (u + v) u := by
      have h1 : w65_dot (u + v) v =
          w65_dot (u + v) (u + v) - w65_dot (u + v) u := by
        have h := w65_dot_add_left u v (u + v)
        have hc1 : w65_dot u (u + v) = w65_dot (u + v) u :=
          w65_dot_comm u (u + v)
        have hc2 : w65_dot v (u + v) = w65_dot (u + v) v :=
          w65_dot_comm v (u + v)
        linear_combination -h - hc1 - hc2
      rw [w65_dot_comm, h1, huv_uv]
      ring
    rw [hdu, hdv] at h
    have h2 : (l (Sum.inr 0) - l (Sum.inr 1)) *
        w65_dot (u + v) u = 0 := by
      linear_combination h
    rcases mul_eq_zero.mp h2 with h3 | h3
    · exact sub_eq_zero.mp h3
    · exact absurd h3 huv_u
  have hα : ∀ i, l (Sum.inl i) = 0 := by
    intro i
    have h := w65_dot_total_eq_zero hl (a i)
    rw [hsplit_dot] at h
    have hsum : (∑ j, l (Sum.inl j) * w65_dot (a j) (a i)) =
        l (Sum.inl i) * w65_dot (a i) (a i) := by
      apply Finset.sum_eq_single i
      · intro j _ hji
        rw [ha_off j i hji, mul_zero]
      · simp
    rw [hsum] at h
    have h2 : l (Sum.inl i) * w65_dot (a i) (a i) = 0 := by
      have h3 : l (Sum.inr 0) * w65_dot u (a i) +
          l (Sum.inr 1) * w65_dot v (a i) = 0 := by
        rw [← hβ, ← mul_add, ← w65_dot_add_left]
        rw [huv_a i, mul_zero]
      linear_combination h - h3
    rcases mul_eq_zero.mp h2 with h3 | h3
    · exact h3
    · exact absurd h3 (ha_diag i)
  have hβ0 : l (Sum.inr 0) = 0 := by
    have h := w65_total_eq_zero_sum hl
    have hsplit : (∑ x, l x • fam x) =
        (∑ i, l (Sum.inl i) • a i) +
          (l (Sum.inr 0) • u + l (Sum.inr 1) • v) := by
      rw [Fintype.sum_sum_type]
      congr 1
      rw [Fin.sum_univ_two]
      simp [hfam]
    rw [hsplit] at h
    have hsum0 : (∑ i, l (Sum.inl i) • a i) = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      rw [hα i, zero_smul]
    rw [hsum0, zero_add, ← hβ] at h
    have h2 : l (Sum.inr 0) • (u + v) = 0 := by
      rw [smul_add]
      exact h
    rcases smul_eq_zero.mp h2 with h3 | h3
    · exact h3
    · exact absurd h3 huv_ne
  ext x
  rcases x with i | j
  · exact hα i
  · fin_cases j
    · exact hβ0
    · exact hβ ▸ hβ0

theorem w65_indep_aug_case2 {K : Type} [Field K] {m : ℕ}
    {ι : Type} [Fintype ι] [DecidableEq ι]
    {a : ι -> (Fin m -> K)} {u v : Fin m -> K} {i1 i2 : ι}
    (hi12 : i1 ≠ i2)
    (ha_diag : ∀ i, w65_dot (a i) (a i) ≠ 0)
    (ha_off : ∀ i j, i ≠ j -> w65_dot (a i) (a j) = 0)
    (hu_off : ∀ i, i ≠ i1 -> w65_dot u (a i) = 0)
    (hv_off : ∀ i, i ≠ i2 -> w65_dot v (a i) = 0)
    (hdet : w65_dot (a i1) (a i1) * w65_dot u u -
      (w65_dot (a i1) u) ^ 2 ≠ 0)
    (hvu : w65_dot v u = 0)
    (hsupport : ∀ α β : K, α • a i2 + β • v = 0 -> α = 0 ∧ β = 0) :
    LinearIndependent K
      (Sum.elim a (fun j : Fin 2 => if j = 0 then u else v)) := by
  classical
  rw [linearIndependent_iff]
  intro l hl
  set fam := Sum.elim a (fun j : Fin 2 => if j = 0 then u else v)
    with hfam
  have hsplit_dot : ∀ test : Fin m -> K,
      (∑ x, l x * w65_dot (fam x) test) =
        (∑ i, l (Sum.inl i) * w65_dot (a i) test) +
          (l (Sum.inr 0) * w65_dot u test +
            l (Sum.inr 1) * w65_dot v test) := by
    intro test
    rw [Fintype.sum_sum_type]
    congr 1
    rw [Fin.sum_univ_two]
    simp [hfam]
  have hα_off : ∀ i, i ≠ i1 -> i ≠ i2 -> l (Sum.inl i) = 0 := by
    intro i hi1 hi2
    have h := w65_dot_total_eq_zero hl (a i)
    rw [hsplit_dot] at h
    have hsum : (∑ j, l (Sum.inl j) * w65_dot (a j) (a i)) =
        l (Sum.inl i) * w65_dot (a i) (a i) := by
      apply Finset.sum_eq_single i
      · intro j _ hji
        rw [ha_off j i hji, mul_zero]
      · simp
    rw [hsum, hu_off i hi1, hv_off i hi2] at h
    have h2 : l (Sum.inl i) * w65_dot (a i) (a i) = 0 := by
      simpa using h
    rcases mul_eq_zero.mp h2 with h3 | h3
    · exact h3
    · exact absurd h3 (ha_diag i)
  have heq1 : l (Sum.inl i1) * w65_dot (a i1) (a i1) +
      l (Sum.inr 0) * w65_dot u (a i1) = 0 := by
    have h := w65_dot_total_eq_zero hl (a i1)
    rw [hsplit_dot] at h
    have hsum : (∑ j, l (Sum.inl j) * w65_dot (a j) (a i1)) =
        l (Sum.inl i1) * w65_dot (a i1) (a i1) := by
      apply Finset.sum_eq_single i1
      · intro j _ hji
        rw [ha_off j i1 hji, mul_zero]
      · simp
    rw [hsum, hv_off i1 hi12] at h
    simpa using h
  have heq2 : l (Sum.inl i1) * w65_dot (a i1) u +
      l (Sum.inr 0) * w65_dot u u = 0 := by
    have h := w65_dot_total_eq_zero hl u
    rw [hsplit_dot] at h
    have hsum : (∑ j, l (Sum.inl j) * w65_dot (a j) u) =
        l (Sum.inl i1) * w65_dot (a i1) u := by
      apply Finset.sum_eq_single i1
      · intro j _ hji
        rw [w65_dot_comm, hu_off j hji, mul_zero]
      · simp
    rw [hsum, hvu] at h
    simpa using h
  have hα1 : l (Sum.inl i1) = 0 := by
    have hcomm : w65_dot u (a i1) = w65_dot (a i1) u :=
      w65_dot_comm u (a i1)
    have h2 : l (Sum.inl i1) *
        (w65_dot (a i1) (a i1) * w65_dot u u -
          (w65_dot (a i1) u) ^ 2) = 0 := by
      rw [hcomm] at heq1
      linear_combination w65_dot u u * heq1 -
        w65_dot (a i1) u * heq2
    rcases mul_eq_zero.mp h2 with h3 | h3
    · exact h3
    · exact absurd h3 hdet
  have hβ0 : l (Sum.inr 0) = 0 := by
    have hcomm : w65_dot u (a i1) = w65_dot (a i1) u :=
      w65_dot_comm u (a i1)
    have h2 : l (Sum.inr 0) *
        (w65_dot (a i1) (a i1) * w65_dot u u -
          (w65_dot (a i1) u) ^ 2) = 0 := by
      rw [hcomm] at heq1
      linear_combination w65_dot (a i1) (a i1) * heq2 -
        w65_dot (a i1) u * heq1
    rcases mul_eq_zero.mp h2 with h3 | h3
    · exact h3
    · exact absurd h3 hdet
  have hα2β1 : l (Sum.inl i2) = 0 ∧ l (Sum.inr 1) = 0 := by
    have h := w65_total_eq_zero_sum hl
    have hsplit : (∑ x, l x • fam x) =
        (∑ i, l (Sum.inl i) • a i) +
          (l (Sum.inr 0) • u + l (Sum.inr 1) • v) := by
      rw [Fintype.sum_sum_type]
      congr 1
      rw [Fin.sum_univ_two]
      simp [hfam]
    rw [hsplit, hβ0] at h
    simp only [zero_smul, zero_add] at h
    have hsum : (∑ i, l (Sum.inl i) • a i) =
        l (Sum.inl i2) • a i2 := by
      apply Finset.sum_eq_single i2
      · intro j _ hji
        by_cases hj1 : j = i1
        · rw [hj1, hα1, zero_smul]
        · rw [hα_off j hj1 hji, zero_smul]
      · simp
    rw [hsum] at h
    exact hsupport _ _ h
  ext x
  rcases x with i | j
  · by_cases hi1 : i = i1
    · rw [hi1]
      exact hα1
    · by_cases hi2 : i = i2
      · rw [hi2]
        exact hα2β1.1
      · exact hα_off i hi1 hi2
  · fin_cases j
    · exact hβ0
    · exact hα2β1.2

theorem w65_indep_aug_one {K : Type} [Field K] {m : ℕ}
    {ι : Type} [Fintype ι] [DecidableEq ι]
    {a : ι -> (Fin m -> K)} {u : Fin m -> K} {i1 : ι}
    (ha_diag : ∀ i, w65_dot (a i) (a i) ≠ 0)
    (ha_off : ∀ i j, i ≠ j -> w65_dot (a i) (a j) = 0)
    (hu_off : ∀ i, i ≠ i1 -> w65_dot u (a i) = 0)
    (hdet : w65_dot (a i1) (a i1) * w65_dot u u -
      (w65_dot (a i1) u) ^ 2 ≠ 0) :
    LinearIndependent K (Sum.elim a (fun _ : Unit => u)) := by
  classical
  rw [linearIndependent_iff]
  intro l hl
  set fam := Sum.elim a (fun _ : Unit => u) with hfam
  have hsplit_dot : ∀ test : Fin m -> K,
      (∑ x, l x * w65_dot (fam x) test) =
        (∑ i, l (Sum.inl i) * w65_dot (a i) test) +
          l (Sum.inr ()) * w65_dot u test := by
    intro test
    rw [Fintype.sum_sum_type]
    congr 1
    simp [hfam]
  have hα_off : ∀ i, i ≠ i1 -> l (Sum.inl i) = 0 := by
    intro i hi1
    have h := w65_dot_total_eq_zero hl (a i)
    rw [hsplit_dot] at h
    have hsum : (∑ j, l (Sum.inl j) * w65_dot (a j) (a i)) =
        l (Sum.inl i) * w65_dot (a i) (a i) := by
      apply Finset.sum_eq_single i
      · intro j _ hji
        rw [ha_off j i hji, mul_zero]
      · simp
    rw [hsum, hu_off i hi1] at h
    have h2 : l (Sum.inl i) * w65_dot (a i) (a i) = 0 := by
      simpa using h
    rcases mul_eq_zero.mp h2 with h3 | h3
    · exact h3
    · exact absurd h3 (ha_diag i)
  have heq1 : l (Sum.inl i1) * w65_dot (a i1) (a i1) +
      l (Sum.inr ()) * w65_dot u (a i1) = 0 := by
    have h := w65_dot_total_eq_zero hl (a i1)
    rw [hsplit_dot] at h
    have hsum : (∑ j, l (Sum.inl j) * w65_dot (a j) (a i1)) =
        l (Sum.inl i1) * w65_dot (a i1) (a i1) := by
      apply Finset.sum_eq_single i1
      · intro j _ hji
        rw [ha_off j i1 hji, mul_zero]
      · simp
    rwa [hsum] at h
  have heq2 : l (Sum.inl i1) * w65_dot (a i1) u +
      l (Sum.inr ()) * w65_dot u u = 0 := by
    have h := w65_dot_total_eq_zero hl u
    rw [hsplit_dot] at h
    have hsum : (∑ j, l (Sum.inl j) * w65_dot (a j) u) =
        l (Sum.inl i1) * w65_dot (a i1) u := by
      apply Finset.sum_eq_single i1
      · intro j _ hji
        rw [w65_dot_comm, hu_off j hji, mul_zero]
      · simp
    rwa [hsum] at h
  have hα1 : l (Sum.inl i1) = 0 := by
    have hcomm : w65_dot u (a i1) = w65_dot (a i1) u :=
      w65_dot_comm u (a i1)
    have h2 : l (Sum.inl i1) *
        (w65_dot (a i1) (a i1) * w65_dot u u -
          (w65_dot (a i1) u) ^ 2) = 0 := by
      rw [hcomm] at heq1
      linear_combination w65_dot u u * heq1 -
        w65_dot (a i1) u * heq2
    rcases mul_eq_zero.mp h2 with h3 | h3
    · exact h3
    · exact absurd h3 hdet
  have hβ : l (Sum.inr ()) = 0 := by
    have hcomm : w65_dot u (a i1) = w65_dot (a i1) u :=
      w65_dot_comm u (a i1)
    have h2 : l (Sum.inr ()) *
        (w65_dot (a i1) (a i1) * w65_dot u u -
          (w65_dot (a i1) u) ^ 2) = 0 := by
      rw [hcomm] at heq1
      linear_combination w65_dot (a i1) (a i1) * heq2 -
        w65_dot (a i1) u * heq1
    rcases mul_eq_zero.mp h2 with h3 | h3
    · exact h3
    · exact absurd h3 hdet
  ext x
  rcases x with i | j
  · by_cases hi1 : i = i1
    · rw [hi1]
      exact hα1
    · exact hα_off i hi1
  · exact hβ

theorem w65_dot_single_right {K : Type} [Field K] {m : ℕ}
    (v : Fin m -> K) (x : Fin m) (c : K) :
    w65_dot v (Pi.single x c) = v x * c := by
  unfold w65_dot
  rw [Finset.sum_eq_single x]
  · simp [Pi.single_eq_same]
  · intro y _ hyx
    simp [Pi.single_eq_of_ne hyx]
  · simp

theorem prove_claim_11 : Audit.A8662.claim_11 := by
  classical
  intro ell n hell A hA
  obtain ⟨hself, hdef⟩ := hA
  haveI : Fact (Nat.Prime ell) := ⟨hell⟩
  by_cases hno : ∀ B ∈ A, ∀ C ∈ A, B ≠ C -> (B ∩ C).card % ell = 0
  · have hle := w65_oddtown_le hself hno
    omega
  · push Not at hno
    obtain ⟨A1, hA1, B1, hB1, hne, hbad⟩ := hno
    have hbad' : (A1 ∩ B1).card % ell ≠ 0 := hbad
    -- Maximal independent set I containing A1.
    set cand := A.powerset.filter (fun I =>
      A1 ∈ I ∧ ∀ X ∈ I, ∀ Y ∈ I, X ≠ Y -> (X ∩ Y).card % ell = 0)
      with hcand
    have hmem_cand : {A1} ∈ cand := by
      simp only [hcand, Finset.mem_filter, Finset.mem_powerset,
        Finset.singleton_subset_iff, Finset.mem_singleton]
      refine ⟨hA1, trivial, ?_⟩
      intro X hX Y hY hXY
      subst hX
      subst hY
      exact absurd rfl hXY
    obtain ⟨I, hI, hImax⟩ :=
      Finset.exists_max_image cand (fun J => J.card) ⟨{A1}, hmem_cand⟩
    rw [hcand] at hI
    obtain ⟨hIpow, hA1I, hIindep⟩ := by
      simpa only [Finset.mem_filter] using hI
    have hIsub : I ⊆ A := Finset.mem_powerset.mp hIpow
    have hA1A : A1 ∈ A := hIsub hA1I
    -- Every outside member has a defect partner in I.
    have hcover : ∀ Z ∈ A, Z ∉ I ->
        ∃ C, C ∈ I ∧ Z ≠ C ∧ (Z ∩ C).card % ell ≠ 0 := by
      intro Z hZ hZnot
      by_contra hcon
      push Not at hcon
      have hmem : insert Z I ∈ cand := by
        simp only [hcand, Finset.mem_filter, Finset.mem_powerset]
        refine ⟨?_, ?_, ?_⟩
        · exact Finset.insert_subset hZ hIsub
        · exact Finset.mem_insert_of_mem hA1I
        · intro X hX Y hY hXY
          rw [Finset.mem_insert] at hX hY
          rcases hX with rfl | hX <;> rcases hY with rfl | hY
          · exact absurd rfl hXY
          · exact hcon Y hY (fun h => hXY h)
          · rw [Finset.inter_comm]
            exact hcon X hX (fun h => hXY h.symm)
          · exact hIindep X hX Y hY hXY
      have hle := hImax (insert Z I) hmem
      rw [Finset.card_insert_of_notMem hZnot] at hle
      omega
    have hcover' : ∀ Z, Z ∈ A \ I ->
        ∃ C, C ∈ I ∧ Z ≠ C ∧ (Z ∩ C).card % ell ≠ 0 := by
      intro Z hZ
      obtain ⟨hZA, hZnot⟩ := Finset.mem_sdiff.mp hZ
      exact hcover Z hZA hZnot
    set f : Finset (Fin n) -> Finset (Fin n) :=
      fun Z => if h : Z ∈ A \ I then Classical.choose (hcover' Z h)
        else ∅ with hfdef
    have hf : ∀ Z, Z ∈ A \ I ->
        f Z ∈ I ∧ Z ≠ f Z ∧ (Z ∩ f Z).card % ell ≠ 0 := by
      intro Z hZ
      rw [hfdef]
      simp only [dif_pos hZ]
      exact Classical.choose_spec (hcover' Z hZ)
    have hB1notI : B1 ∉ I := by
      intro hB1I
      exact hbad' (hIindep A1 hA1I B1 hB1I hne)
    have hB1A : B1 ∈ A := hB1
    -- Partner map is injective: defect degree at most one.
    have hf_inj : Set.InjOn f ↑(A \ I) := by
      intro Z1 hZ1 Z2 hZ2 hEq
      simp only [Finset.mem_coe, Finset.mem_sdiff] at hZ1 hZ2
      obtain ⟨hZ1A, hZ1not⟩ := hZ1
      obtain ⟨hZ2A, hZ2not⟩ := hZ2
      obtain ⟨hC1, hZ1C1, hbad1⟩ := hf Z1 (Finset.mem_sdiff.mpr ⟨hZ1A, hZ1not⟩)
      obtain ⟨hC2, hZ2C2, hbad2⟩ := hf Z2 (Finset.mem_sdiff.mpr ⟨hZ2A, hZ2not⟩)
      have hC : f Z1 ∈ A := hIsub hC1
      have hle := hdef (f Z1) hC
      have hZ1mem : Z1 ∈ A.filter
          (fun C => C ≠ f Z1 ∧ (f Z1 ∩ C).card % ell ≠ 0) := by
        simp only [Finset.mem_filter]
        refine ⟨hZ1A, hZ1C1, ?_⟩
        rwa [Finset.inter_comm]
      have hZ2mem : Z2 ∈ A.filter
          (fun C => C ≠ f Z1 ∧ (f Z1 ∩ C).card % ell ≠ 0) := by
        simp only [Finset.mem_filter]
        refine ⟨hZ2A, ?_, ?_⟩
        · intro hcon
          exact hZ2C2 (hEq ▸ hcon)
        · rw [← hEq, Finset.inter_comm] at hbad2
          exact hbad2
      exact Finset.card_le_one.mp hle Z1 hZ1mem Z2 hZ2mem
    have hcard_out : (A \ I).card ≤ I.card := by
      apply Finset.card_le_card_of_injOn f _ hf_inj
      intro Z hZ
      exact (hf Z hZ).1
    have hAcard : A.card ≤ 2 * I.card := by
      have h := Finset.card_sdiff_add_card_eq_card hIsub
      omega
    -- Characteristic vectors of I are pairwise orthogonal, self dot nonzero.
    set a : ↥I -> (Fin n -> ZMod ell) :=
      fun i => w65_char (ZMod ell) i.val with ha
    have ha_diag : ∀ i, w65_dot (a i) (a i) ≠ 0 := by
      intro i
      rw [ha, w65_dot_char]
      simp only [Finset.inter_self]
      exact w65_cast_ne_zero_of_mod (hself i.val (hIsub i.property))
    have ha_off : ∀ i j, i ≠ j -> w65_dot (a i) (a j) = 0 := by
      intro i j hij
      rw [ha, w65_dot_char]
      apply w65_cast_eq_zero_of_mod
      apply hIindep i.val i.property j.val j.property
      intro hcon
      exact hij (Subtype.ext hcon)
    have hB1off : ∀ X ∈ I, X ≠ A1 -> (B1 ∩ X).card % ell = 0 := by
      intro X hX hXA
      by_contra hcon
      have hle := hdef B1 hB1A
      have hAmem : A1 ∈ A.filter
          (fun C => C ≠ B1 ∧ (B1 ∩ C).card % ell ≠ 0) := by
        simp only [Finset.mem_filter]
        exact ⟨hA1A, fun h => hne h, by rw [Finset.inter_comm]; exact hbad'⟩
      have hXmem : X ∈ A.filter
          (fun C => C ≠ B1 ∧ (B1 ∩ C).card % ell ≠ 0) := by
        simp only [Finset.mem_filter]
        exact ⟨hIsub hX, fun h => by rw [h] at hX; exact hB1notI hX, hcon⟩
      exact hXA (Finset.card_le_one.mp hle A1 hAmem X hXmem).symm
    set a1 : ↥I := ⟨A1, hA1I⟩ with ha1
    set b1 : Fin n -> ZMod ell := w65_char (ZMod ell) B1 with hb1
    set c : ZMod ell := w65_dot (a a1) b1 with hc
    set D1 : ZMod ell := w65_dot (a a1) (a a1) with hD1
    set E1 : ZMod ell := w65_dot b1 b1 with hE1
    have hc_ne : c ≠ 0 := by
      rw [hc, ha, hb1, w65_dot_char]
      exact w65_cast_ne_zero_of_mod hbad
    have hD1_ne : D1 ≠ 0 := ha_diag a1
    have hE1_ne : E1 ≠ 0 := by
      rw [hE1, hb1, w65_dot_char]
      simp only [Finset.inter_self]
      exact w65_cast_ne_zero_of_mod (hself B1 hB1A)
    have hu_off1 : ∀ i, i ≠ a1 -> w65_dot b1 (a i) = 0 := by
      intro i hi
      rw [hb1, ha, w65_dot_char]
      apply w65_cast_eq_zero_of_mod
      exact hB1off i.val i.property (fun h => hi (Subtype.ext h))
    by_cases hcase : D1 * E1 = c ^ 2
    · -- Case 1: determinant zero.
      set v : Fin n -> ZMod ell := D1 • b1 + (-c) • (a a1) with hv
      have hv_ne : v ≠ 0 := by
        intro hv0
        have hB1sub : B1 ⊆ A1 := by
          intro x hx
          by_contra hxA
          have hx0 := congrFun hv0 x
          have hcharB : b1 x = 1 := by
            simp only [hb1, w65_char_apply, hx, if_true]
          have hxA' : x ∉ (a1 : ↥I).val := hxA
          have hcharA : (a a1) x = 0 := by
            simp only [ha, w65_char_apply, hxA', if_false]
          rw [hv] at hx0
          simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply,
            smul_eq_mul] at hx0
          rw [hcharB, hcharA] at hx0
          simp only [mul_one, mul_zero, add_zero] at hx0
          exact hD1_ne hx0
        have hA1sub : A1 ⊆ B1 := by
          intro x hx
          by_contra hxB
          have hx0 := congrFun hv0 x
          have hcharB : b1 x = 0 := by
            simp only [hb1, w65_char_apply, hxB, if_false]
          have hx' : x ∈ (a1 : ↥I).val := hx
          have hcharA : (a a1) x = 1 := by
            simp only [ha, w65_char_apply, hx', if_true]
          rw [hv] at hx0
          simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply,
            smul_eq_mul] at hx0
          rw [hcharB, hcharA] at hx0
          simp only [mul_zero, mul_one, zero_add] at hx0
          exact hc_ne (neg_eq_zero.mp hx0)
        exact hne (Finset.Subset.antisymm hA1sub hB1sub)
      obtain ⟨x, hx⟩ := Function.ne_iff.mp hv_ne
      simp only [Pi.zero_apply] at hx
      set v1 : Fin n -> ZMod ell := Pi.single x 1 with hv1
      set v2 : Fin n -> ZMod ell := v - v1 with hv2
      have hdot_v_a : ∀ i, w65_dot v (a i) = 0 := by
        intro i
        rw [hv, w65_dot_add_left, w65_dot_smul_left, w65_dot_smul_left]
        by_cases hi : i = a1
        · rw [hi]
          have h1 : w65_dot b1 (a a1) = c := by
            rw [hc, w65_dot_comm]
          have h2 : w65_dot (a a1) (a a1) = D1 := rfl
          rw [h1, h2]
          ring
        · rw [hu_off1 i hi, w65_dot_comm (a a1) (a i), ha_off i a1 hi]
          simp
      have hdot_v_v : w65_dot v v = 0 := by
        have hbv : w65_dot b1 v = D1 * E1 + (-c) * c := by
          rw [hv, w65_dot_add_right, w65_dot_smul_right,
            w65_dot_smul_right]
          have h1 : w65_dot b1 (a a1) = c := by
            rw [hc, w65_dot_comm]
          rw [h1]
        have hav : w65_dot (a a1) v = 0 := by
          rw [hv, w65_dot_add_right, w65_dot_smul_right,
            w65_dot_smul_right]
          rw [hc]
          ring
        rw [hv, w65_dot_add_left, w65_dot_smul_left, w65_dot_smul_left,
          hbv, hav]
        rw [hcase]
        ring
      have hdot_v_v1 : w65_dot v v1 ≠ 0 := by
        rw [hv1, w65_dot_single_right]
        simpa using hx
      have hindep2 : LinearIndependent (ZMod ell)
          (Sum.elim a (fun j : Fin 2 => if j = 0 then v1 else v2)) := by
        apply w65_indep_aug_case1 ha_diag ha_off
        · intro i
          have h : v1 + v2 = v := by rw [hv2, add_sub_cancel]
          rw [h]
          exact hdot_v_a i
        · have h : v1 + v2 = v := by rw [hv2, add_sub_cancel]
          rw [h]
          exact hdot_v_v
        · have h : v1 + v2 = v := by rw [hv2, add_sub_cancel]
          rw [h]
          exact hdot_v_v1
        · have h : v1 + v2 = v := by rw [hv2, add_sub_cancel]
          rw [h]
          exact hv_ne
      have hcard := w65_card_le_of_indep hindep2
      rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_fin] at hcard
      have hIge : 1 ≤ I.card := Finset.card_pos.mpr ⟨A1, hA1I⟩
      omega
    · -- Case 2: determinant nonzero.
      have hdet : D1 * E1 - c ^ 2 ≠ 0 := sub_ne_zero.mpr hcase
      have hdet' : w65_dot (a a1) (a a1) * w65_dot b1 b1 -
          (w65_dot (a a1) b1) ^ 2 ≠ 0 := hdet
      by_cases ht : 2 ≤ (A \ I).card
      · -- Second outside member B2.
        obtain ⟨X, hXmem, Y, hYmem, hXY⟩ :=
          Finset.one_lt_card.mp (by omega : 1 < (A \ I).card)
        simp only [Finset.mem_sdiff] at hXmem hYmem
        obtain ⟨hXA, hXnot⟩ := hXmem
        obtain ⟨hYA, hYnot⟩ := hYmem
        have hpair : ∃ B2 : Finset (Fin n), B2 ∈ A ∧ B2 ∉ I ∧ B2 ≠ B1 := by
          by_cases h2 : X = B1
          · exact ⟨Y, hYA, hYnot, fun h =>
              hXY (h2.trans h.symm)⟩
          · exact ⟨X, hXA, hXnot, h2⟩
        obtain ⟨B2, hB2A, hB2not, hB2ne⟩ := hpair
        have hB2mem' : B2 ∈ A \ I :=
          Finset.mem_sdiff.mpr ⟨hB2A, hB2not⟩
        set b2 : Fin n -> ZMod ell := w65_char (ZMod ell) B2 with hb2
        set a2 : ↥I := ⟨f B2, (hf B2 hB2mem').1⟩ with ha2
        have ha2ne : a2 ≠ a1 := by
          intro hcon
          have hA2eq : f B2 = A1 := congrArg Subtype.val hcon
          have hle := hdef A1 hA1A
          have hB1mem : B1 ∈ A.filter
              (fun C => C ≠ A1 ∧ (A1 ∩ C).card % ell ≠ 0) := by
            simp only [Finset.mem_filter]
            exact ⟨hB1A, fun h => hne h.symm, hbad'⟩
          have hB2mem : B2 ∈ A.filter
              (fun C => C ≠ A1 ∧ (A1 ∩ C).card % ell ≠ 0) := by
            simp only [Finset.mem_filter]
            refine ⟨hB2A, fun h => hB2not (h ▸ hA1I), ?_⟩
            rw [← hA2eq, Finset.inter_comm]
            exact (hf B2 hB2mem').2.2
          exact hB2ne (Finset.card_le_one.mp hle B1 hB1mem B2 hB2mem).symm
        have hB2off : ∀ X ∈ I, X ≠ f B2 -> (B2 ∩ X).card % ell = 0 := by
          intro X hX hXA
          by_contra hcon
          have hle := hdef B2 hB2A
          have hAmem : f B2 ∈ A.filter
              (fun C => C ≠ B2 ∧ (B2 ∩ C).card % ell ≠ 0) := by
            simp only [Finset.mem_filter]
            refine ⟨hIsub (hf B2 hB2mem').1, ?_, ?_⟩
            · intro hcon2
              exact (hf B2 hB2mem').2.1 hcon2.symm
            · exact (hf B2 hB2mem').2.2
          have hXmem : X ∈ A.filter
              (fun C => C ≠ B2 ∧ (B2 ∩ C).card % ell ≠ 0) := by
            simp only [Finset.mem_filter]
            exact ⟨hIsub hX, fun h => by rw [h] at hX; exact hB2not hX, hcon⟩
          exact hXA (Finset.card_le_one.mp hle (f B2) hAmem X hXmem).symm
        have hv_off2 : ∀ i, i ≠ a2 -> w65_dot b2 (a i) = 0 := by
          intro i hi
          rw [hb2, ha, w65_dot_char]
          apply w65_cast_eq_zero_of_mod
          exact hB2off i.val i.property (fun h => hi (Subtype.ext h))
        have hvu : w65_dot b2 b1 = 0 := by
          rw [hb2, hb1, w65_dot_char]
          apply w65_cast_eq_zero_of_mod
          by_contra hcon
          have hle := hdef B2 hB2A
          have hAmem : f B2 ∈ A.filter
              (fun C => C ≠ B2 ∧ (B2 ∩ C).card % ell ≠ 0) := by
            simp only [Finset.mem_filter]
            refine ⟨hIsub (hf B2 hB2mem').1, ?_, ?_⟩
            · intro hcon2
              exact (hf B2 hB2mem').2.1 hcon2.symm
            · exact (hf B2 hB2mem').2.2
          have hB1mem : B1 ∈ A.filter
              (fun C => C ≠ B2 ∧ (B2 ∩ C).card % ell ≠ 0) := by
            simp only [Finset.mem_filter]
            refine ⟨hB1A, hB2ne.symm, ?_⟩
            exact hcon
          have hEq : f B2 = B1 :=
            Finset.card_le_one.mp hle (f B2) hAmem B1 hB1mem
          have hfin : f B2 ∈ I := (hf B2 hB2mem').1
          rw [hEq] at hfin
          exact hB1notI hfin
        have hsupport : ∀ α β : ZMod ell,
            α • (a a2) + β • b2 = 0 -> α = 0 ∧ β = 0 := by
          intro α β hab
          have hpt : ∀ x : Fin n,
              α * (w65_char (ZMod ell) (f B2)) x +
                β * (w65_char (ZMod ell) B2) x = 0 := by
            intro x
            have hx0 := congrFun hab x
            simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply,
              smul_eq_mul, ha, hb2] at hx0
            exact hx0
          have hA2ne : (f B2).Nonempty := by
            by_contra hempty
            rw [Finset.not_nonempty_iff_eq_empty] at hempty
            have h0 : (f B2).card % ell = 0 := by
              rw [hempty]
              simp
            exact (hself (f B2) (hIsub (hf B2 hB2mem').1)) h0
          have hB2ne' : B2.Nonempty := by
            by_contra hempty
            rw [Finset.not_nonempty_iff_eq_empty] at hempty
            have h0 : B2.card % ell = 0 := by
              rw [hempty]
              simp
            exact (hself B2 hB2A) h0
          obtain ⟨xA, hxA⟩ := hA2ne
          obtain ⟨xB, hxB⟩ := hB2ne'
          by_cases hα : α = 0
          · refine ⟨hα, ?_⟩
            have h := hpt xB
            rw [hα, zero_mul, zero_add] at h
            simp only [w65_char_apply, hxB, if_true, mul_one] at h
            exact h
          · by_cases hβ : β = 0
            · refine ⟨?_, hβ⟩
              have h := hpt xA
              rw [hβ, zero_mul, add_zero] at h
              simpa only [w65_char_apply, hxA, if_true, mul_one] using h
            · have hsub1 : f B2 ⊆ B2 := by
                intro x hx
                by_contra hxB
                have h := hpt x
                simp only [w65_char_apply, hx, if_true, hxB, if_false,
                  mul_one, mul_zero, add_zero] at h
                exact hα h
              have hsub2 : B2 ⊆ f B2 := by
                intro x hx
                by_contra hxA
                have h := hpt x
                simp only [w65_char_apply, hxA, if_false, hx, if_true,
                  mul_zero, mul_one, zero_add] at h
                exact hβ h
              exact absurd (Finset.Subset.antisymm hsub1 hsub2) (by
                intro hcon
                exact hB2not (hcon ▸ (hf B2 hB2mem').1))
        have hindep2 : LinearIndependent (ZMod ell)
            (Sum.elim a (fun j : Fin 2 => if j = 0 then b1 else b2)) := by
          apply w65_indep_aug_case2 ha2ne.symm ha_diag ha_off hu_off1 hv_off2
            hdet' hvu hsupport
        have hcard := w65_card_le_of_indep hindep2
        rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_fin] at hcard
        have hIge : 1 ≤ I.card := Finset.card_pos.mpr ⟨A1, hA1I⟩
        omega
      · -- At most one outside member.
        have ht1 : (A \ I).card ≤ 1 := by omega
        have hindep1 : LinearIndependent (ZMod ell)
            (Sum.elim a (fun _ : Unit => b1)) := by
          apply w65_indep_aug_one ha_diag ha_off hu_off1 hdet'
        have hcard := w65_card_le_of_indep hindep1
        rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_unit] at hcard
        have h := Finset.card_sdiff_add_card_eq_card hIsub
        omega

-- Counting lemma for Lemma 11: in a subspace V, at most 2^(dim V)
-- vectors u have u + a 0-1 valued, for any fixed shift a.
open Classical in
theorem w65_affine_zero_one_card_le_aux {ell n : ℕ} :
    ∀ r : ℕ, ∀ (V : Submodule (ZMod ell) (Fin n -> ZMod ell))
      (a : Fin n -> ZMod ell) [Fact (Nat.Prime ell)],
      Module.finrank (ZMod ell) V ≤ r ->
      (Finset.univ.filter (fun u => u ∈ V ∧
        ∀ x, u x + a x = 0 ∨ u x + a x = 1)).card ≤ 2 ^ r := by
  classical
  intro r
  induction r with
  | zero =>
    intro V a _ hfin
    have hV : V = ⊥ := by
      rw [← Submodule.finrank_eq_zero (R := ZMod ell)]
      exact Nat.le_zero.mp hfin
    have hsub : Finset.univ.filter (fun u => u ∈ V ∧
        ∀ x, u x + a x = 0 ∨ u x + a x = 1) ⊆ {0} := by
      intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
      simp only [Finset.mem_singleton]
      rw [hV] at hu
      exact (Submodule.mem_bot (ZMod ell)).mp hu.1
    calc (Finset.univ.filter (fun u => u ∈ V ∧
          ∀ x, u x + a x = 0 ∨ u x + a x = 1)).card
        ≤ ({0} : Finset (Fin n -> ZMod ell)).card :=
          Finset.card_le_card hsub
      _ = 1 := Finset.card_singleton 0
      _ = 2 ^ 0 := by norm_num
  | succ r ih =>
    intro V a _ hfin
    by_cases hle : Module.finrank (ZMod ell) V ≤ r
    · calc (Finset.univ.filter (fun u => u ∈ V ∧
            ∀ x, u x + a x = 0 ∨ u x + a x = 1)).card
          ≤ 2 ^ r := ih V a hle
        _ ≤ 2 ^ (r + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.le_succ r)
    · have hfr : Module.finrank (ZMod ell) V = r + 1 := by omega
      -- Pick a nonzero vector v in V and a coordinate where it is nonzero.
      have hne : V ≠ ⊥ := by
        intro hV0
        rw [hV0, finrank_bot] at hfr
        omega
      obtain ⟨v, hvV, hv0⟩ : ∃ v ∈ V, v ≠ 0 := by
        by_contra hcon
        push Not at hcon
        exact hne (by
          ext u
          constructor
          · intro hu
            rw [Submodule.mem_bot]
            exact hcon u hu
          · intro hu
            rw [Submodule.mem_bot] at hu
            rw [hu]
            exact V.zero_mem)
      obtain ⟨x, hx⟩ : ∃ x, v x ≠ 0 := by
        by_contra hcon
        push Not at hcon
        exact hv0 (funext hcon)
      -- Evaluation at x, as a linear map on the whole space.
      set E : (Fin n -> ZMod ell) →ₗ[ZMod ell] ZMod ell :=
        { toFun := fun u => u x
          map_add' := fun u w => by simp [Pi.add_apply]
          map_smul' := fun c u => by simp [Pi.smul_apply, smul_eq_mul] }
        with hE
      set V0 : Submodule (ZMod ell) (Fin n -> ZMod ell) :=
        V ⊓ LinearMap.ker E with hV0
      have hEV : E v ≠ 0 := hx
      have hfinV0 : Module.finrank (ZMod ell) V0 ≤ r := by
        have hsurj : LinearMap.range (E.comp V.subtype) = ⊤ := by
          rw [LinearMap.range_eq_top]
          intro y
          refine ⟨(y / v x) • ⟨v, hvV⟩, ?_⟩
          change ((y / v x) • v) x = y
          rw [Pi.smul_apply, smul_eq_mul, div_mul_cancel₀ _ hx]
        have hker : LinearMap.ker (E.comp V.subtype) =
            (V0.comap V.subtype) := by
          ext u
          simp only [LinearMap.mem_ker, LinearMap.comp_apply,
            Submodule.coe_subtype, Submodule.mem_comap, hV0]
          constructor
          · intro h
            exact ⟨u.property, by simpa [hE] using h⟩
          · intro h
            simpa [hE] using h.2
        have h1 := LinearMap.finrank_range_add_finrank_ker (E.comp V.subtype)
        rw [hsurj, hker] at h1
        simp only [finrank_top, Module.finrank_self] at h1
        have hfincomap : Module.finrank (ZMod ell) ↥(V0.comap V.subtype) =
            Module.finrank (ZMod ell) V0 := by
          have h1 : Submodule.map V.subtype (V0.comap V.subtype) = V0 := by
            rw [Submodule.map_comap_subtype]
            exact inf_eq_right.mpr (show V0 ≤ V from inf_le_left)
          conv_rhs => rw [← h1]
          exact (Submodule.finrank_map_subtype_eq V (V0.comap V.subtype)).symm
        rw [hfincomap] at h1
        omega
      -- Split the counted set by the value of u x + a x.
      set S : Finset (Fin n -> ZMod ell) := Finset.univ.filter
        (fun u => u ∈ V ∧ ∀ y, u y + a y = 0 ∨ u y + a y = 1) with hS
      have hsplit2 : S.filter (fun u => ¬ (u x + a x = 0)) =
          S.filter (fun u => u x + a x = 1) := by
        apply Finset.filter_congr
        intro u hu
        have h01 : u x + a x = 0 ∨ u x + a x = 1 := by
          simp only [hS, Finset.mem_filter, Finset.mem_univ,
            true_and] at hu
          exact hu.2 x
        constructor
        · intro hneg
          rcases h01 with h0 | h1
          · exact absurd h0 hneg
          · exact h1
        · intro h1 h0
          rw [h1] at h0
          exact one_ne_zero h0
      have hsplit : S.card =
          (S.filter (fun u => u x + a x = 0)).card +
          (S.filter (fun u => u x + a x = 1)).card := by
        have h := (Finset.card_filter_add_card_filter_not
          (fun u : Fin n -> ZMod ell => u x + a x = 0) (s := S)).symm
        rw [hsplit2] at h
        exact h
      rw [hsplit]
      have hbound : ∀ s : ZMod ell, s = 0 ∨ s = 1 ->
          (S.filter (fun u => u x + a x = s)).card ≤ 2 ^ r := by
        intro s hs
        -- Shift by a fixed vector with u0 x = s - a x.
        set u0 : Fin n -> ZMod ell := ((s - a x) / v x) • v with hu0
        have hu0V : u0 ∈ V := V.smul_mem _ hvV
        have hu0x : u0 x = s - a x := by
          rw [hu0, Pi.smul_apply, smul_eq_mul]
          exact div_mul_cancel₀ _ hx
        have hmap : (S.filter (fun u => u x + a x = s)).card ≤
            (Finset.univ.filter (fun u => u ∈ V0 ∧
              ∀ y, u y + (a + u0) y = 0 ∨ u y + (a + u0) y = 1)).card := by
          apply Finset.card_le_card_of_injOn (fun u => u - u0)
          · intro u hu
            obtain ⟨huS, hux⟩ := Finset.mem_filter.mp hu
            simp only [hS, Finset.mem_filter, Finset.mem_univ,
              true_and] at huS
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨?_, ?_⟩, ?_⟩
            · exact V.sub_mem huS.1 hu0V
            · change (u - u0) x = 0
              rw [Pi.sub_apply, hu0x]
              have h1 : u x + a x = s := hux
              have h2 : u x = s - a x := by
                rw [← h1]
                ring
              rw [h2]
              ring
            · intro y
              have h01 := huS.2 y
              have h3 : (u - u0) y + (a + u0) y = u y + a y := by
                simp only [Pi.sub_apply, Pi.add_apply]
                ring
              rw [h3]
              exact h01
          · intro u _ w _ h
            exact sub_left_injective h
        calc (S.filter (fun u => u x + a x = s)).card
            ≤ (Finset.univ.filter (fun u => u ∈ V0 ∧
              ∀ y, u y + (a + u0) y = 0 ∨
                u y + (a + u0) y = 1)).card := hmap
          _ ≤ 2 ^ r := ih V0 (a + u0) hfinV0
      have hb0 := hbound 0 (Or.inl rfl)
      have hb1 := hbound 1 (Or.inr rfl)
      calc (S.filter (fun u => u x + a x = 0)).card +
            (S.filter (fun u => u x + a x = 1)).card
          ≤ 2 ^ r + 2 ^ r := by omega
        _ = 2 ^ (r + 1) := by ring

theorem w65_dot_zero_right {K : Type} [Field K] {m : ℕ}
    (u : Fin m -> K) : w65_dot u 0 = 0 := by
  unfold w65_dot
  simp

theorem prove_claim_7 : Audit.A8662.claim_7 := by
  classical
  intro ell n t hell ht b W hb_inj hb01 hbW hnondeg hident
  haveI : Fact (Nat.Prime ell) := ⟨hell⟩
  set b1 := b ⟨0, ht⟩ with hb1
  have hdot : ∀ i j, w65_dot b1 b1 * w65_dot (b i) (b j) =
      w65_dot b1 (b i) * w65_dot b1 (b j) ∧
      w65_dot b1 (b i) * w65_dot b1 (b j) ≠ 0 := by
    intro i j
    exact hident i j
  have hb1ne : w65_dot b1 b1 ≠ 0 := by
    have h := (hdot ⟨0, ht⟩ ⟨0, ht⟩).2
    intro h0
    rw [h0, mul_zero] at h
    exact h rfl
  set cvec : Fin t -> (Fin n -> ZMod ell) :=
    fun i => w65_dot b1 b1 • b i + (- w65_dot b1 (b i)) • b1 with hcvec
  set B : Submodule (ZMod ell) (Fin n -> ZMod ell) :=
    Submodule.span (ZMod ell) (Set.range b) with hB
  set C : Submodule (ZMod ell) (Fin n -> ZMod ell) :=
    Submodule.span (ZMod ell) (Set.range cvec) with hC
  have hBmem : ∀ i, b i ∈ B := fun i => Submodule.subset_span ⟨i, rfl⟩
  have hCmem : ∀ i, cvec i ∈ C := fun i => Submodule.subset_span ⟨i, rfl⟩
  have hB_le_W : B ≤ W := by
    rw [hB, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact hbW i
  have hC_le_W : C ≤ W := by
    rw [hC, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    rw [hcvec]
    exact W.add_mem (W.smul_mem _ (hbW i)) (W.smul_mem _ (hbW ⟨0, ht⟩))
  have hC_le_B : C ≤ B := by
    rw [hC, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    rw [hcvec]
    exact B.add_mem (B.smul_mem _ (hBmem i))
      (B.smul_mem _ (hBmem ⟨0, ht⟩))
  have hdot_c_b1 : ∀ i, w65_dot (cvec i) b1 = 0 := by
    intro i
    rw [hcvec, w65_dot_add_left, w65_dot_smul_left, w65_dot_smul_left]
    have h1 : w65_dot (b i) b1 = w65_dot b1 (b i) := w65_dot_comm _ _
    rw [h1]
    ring
  have hb1_notin_C : b1 ∉ C := by
    intro h
    have hgen : ∀ v ∈ C, w65_dot v b1 = 0 := by
      intro v hv
      induction hv using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨i, rfl⟩ := hx
        exact hdot_c_b1 i
      | zero => exact w65_dot_zero_left b1
      | add x y _ _ hx hy => rw [w65_dot_add_left, hx, hy, add_zero]
      | smul c x _ hx => rw [w65_dot_smul_left, hx, mul_zero]
    exact hb1ne (hgen b1 h)
  have hB_le_sup : B ≤ C ⊔ Submodule.span (ZMod ell) {b1} := by
    rw [hB, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    have hdecomp : cvec i + w65_dot b1 (b i) • b1 =
        w65_dot b1 b1 • b i := by
      rw [hcvec, add_assoc, ← add_smul, neg_add_cancel, zero_smul,
        add_zero]
    have hmem1 : (w65_dot b1 b1)⁻¹ • cvec i ∈
        C ⊔ Submodule.span (ZMod ell) {b1} :=
      Submodule.mem_sup_left (C.smul_mem _ (hCmem i))
    have hmem2 : (w65_dot b1 b1)⁻¹ • (w65_dot b1 (b i) • b1) ∈
        C ⊔ Submodule.span (ZMod ell) {b1} := by
      apply Submodule.mem_sup_right
      rw [← smul_assoc]
      exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
    have hmem : (w65_dot b1 b1)⁻¹ •
        (cvec i + w65_dot b1 (b i) • b1) ∈
        C ⊔ Submodule.span (ZMod ell) {b1} := by
      rw [smul_add]
      exact add_mem hmem1 hmem2
    rw [hdecomp, smul_smul, inv_mul_cancel₀ hb1ne, one_smul] at hmem
    exact hmem
  have hfinC_lt : Module.finrank (ZMod ell) C <
      Module.finrank (ZMod ell) B := by
    apply Submodule.finrank_strictMono
    refine ⟨hC_le_B, fun hle => hb1_notin_C (hle (hBmem ⟨0, ht⟩))⟩
  have hfinB_le : Module.finrank (ZMod ell) B ≤
      Module.finrank (ZMod ell) C + 1 := by
    have h1 : Module.finrank (ZMod ell)
        ↥(C ⊔ Submodule.span (ZMod ell) {b1}) =
        Module.finrank (ZMod ell) C + 1 := by
      exact Submodule.finrank_sup_span_singleton hb1_notin_C
    calc Module.finrank (ZMod ell) B
        ≤ Module.finrank (ZMod ell)
            ↥(C ⊔ Submodule.span (ZMod ell) {b1}) :=
          Submodule.finrank_mono hB_le_sup
      _ = Module.finrank (ZMod ell) C + 1 := h1
  -- Bilinear form on W given by the dot product.
  set BW : LinearMap.BilinForm (ZMod ell) ↥W :=
    (Matrix.toBilin' (1 : Matrix (Fin n) (Fin n) (ZMod ell))).restrict W
    with hBW
  have hBWapply : ∀ u v : ↥W, BW u v = w65_dot u.val v.val := by
    intro u v
    rw [hBW, LinearMap.BilinForm.restrict_apply,
      LinearMap.domRestrict_apply, Matrix.toBilin'_apply]
    unfold w65_dot
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      simp [Matrix.one_apply, Ne.symm hji]
    · simp
  have hBWnondeg : BW.Nondegenerate := by
    rw [LinearMap.BilinForm.nondegenerate_iff_ker_eq_bot,
      LinearMap.ker_eq_bot']
    intro u hu
    by_contra hu0
    have huval : u.val ≠ 0 := fun h => hu0 (Subtype.ext h)
    obtain ⟨v, hvW, hvne⟩ := hnondeg u.val u.property huval
    have h0 : BW u ⟨v, hvW⟩ = 0 := by
      rw [hu]
      rfl
    rw [hBWapply] at h0
    exact hvne h0
  set C' : Submodule (ZMod ell) ↥W := C.comap W.subtype with hC'
  set B' : Submodule (ZMod ell) ↥W := B.comap W.subtype with hB'
  have hfinC' : Module.finrank (ZMod ell) C' =
      Module.finrank (ZMod ell) C := by
    have h1 : Submodule.map W.subtype C' = C := by
      rw [Submodule.map_comap_subtype]
      exact inf_eq_right.mpr hC_le_W
    conv_rhs => rw [← h1]
    exact (Submodule.finrank_map_subtype_eq W C').symm
  have hfinB' : Module.finrank (ZMod ell) B' =
      Module.finrank (ZMod ell) B := by
    have h1 : Submodule.map W.subtype B' = B := by
      rw [Submodule.map_comap_subtype]
      exact inf_eq_right.mpr hB_le_W
    conv_rhs => rw [← h1]
    exact (Submodule.finrank_map_subtype_eq W B').symm
  have hB_le_orth : B' ≤ BW.orthogonal C' := by
    intro u hu
    rw [LinearMap.BilinForm.mem_orthogonal_iff]
    intro c hc
    have hcC : c.val ∈ C := hc
    have huB : u.val ∈ B := hu
    have hgen : ∀ x ∈ C, ∀ y ∈ B, w65_dot x y = 0 := by
      intro x hx
      induction hx using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨i, rfl⟩ := hx
        intro y hy
        induction hy using Submodule.span_induction with
        | mem y hy =>
          obtain ⟨j, rfl⟩ := hy
          rw [hcvec, w65_dot_add_left, w65_dot_smul_left,
            w65_dot_smul_left]
          have hid := (hdot i j).1
          linear_combination hid
        | zero => simp [w65_dot_zero_right]
        | add x y _ _ hx hy =>
          rw [w65_dot_add_right, hx, hy, add_zero]
        | smul c x _ hx =>
          rw [w65_dot_smul_right, hx, mul_zero]
      | zero =>
        intro y _
        exact w65_dot_zero_left y
      | add x y _ _ hx hy =>
        intro z hz
        rw [w65_dot_add_left, hx z hz, hy z hz, add_zero]
      | smul c x _ hx =>
        intro z hz
        rw [w65_dot_smul_left, hx z hz, mul_zero]
    rw [hBWapply]
    exact hgen c.val hcC u.val huB
  have hle2 : Module.finrank (ZMod ell) B ≤
      Module.finrank (ZMod ell) ↥W - Module.finrank (ZMod ell) C := by
    calc Module.finrank (ZMod ell) B
        = Module.finrank (ZMod ell) B' := hfinB'.symm
      _ ≤ Module.finrank (ZMod ell) ↥(BW.orthogonal C') :=
          Submodule.finrank_mono hB_le_orth
      _ = Module.finrank (ZMod ell) ↥W -
            Module.finrank (ZMod ell) C' :=
          LinearMap.BilinForm.finrank_orthogonal hBWnondeg C'
      _ = Module.finrank (ZMod ell) ↥W -
            Module.finrank (ZMod ell) C := by rw [hfinC']
  -- Counting: b_i and 0 are t + 1 distinct 0-1 vectors in B.
  have hb_ne : ∀ i, b i ≠ 0 := by
    intro i hi
    have h := (hdot i ⟨0, ht⟩).2
    rw [hi, w65_dot_zero_right, zero_mul] at h
    exact h rfl
  have hcount : t + 1 ≤ 2 ^ Module.finrank (ZMod ell) B := by
    have hcard : (insert (0 : Fin n -> ZMod ell)
        (Finset.univ.image b)).card = t + 1 := by
      rw [Finset.card_insert_of_notMem, Finset.card_image_of_injective _
        hb_inj, Finset.card_univ, Fintype.card_fin]
      intro hmem
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hmem
      exact hb_ne i hi
    have hle : (insert (0 : Fin n -> ZMod ell)
        (Finset.univ.image b)).card ≤
        (Finset.univ.filter (fun u => u ∈ B ∧
          ∀ x, u x = 0 ∨ u x = 1)).card := by
      apply Finset.card_le_card
      intro u hu
      simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ,
        true_and] at hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hu with rfl | ⟨i, _, rfl⟩
      · exact ⟨B.zero_mem, fun x => Or.inl (Pi.zero_apply x)⟩
      · exact ⟨hBmem i, hb01 i⟩
    have hfilter : Finset.univ.filter (fun u => u ∈ B ∧
        ∀ x, u x = 0 ∨ u x = 1) =
        Finset.univ.filter (fun u => u ∈ B ∧
          ∀ x, u x + (0 : Fin n -> ZMod ell) x = 0 ∨
            u x + (0 : Fin n -> ZMod ell) x = 1) := by
      apply Finset.filter_congr
      intro u _
      simp
    rw [hfilter] at hle
    have hle2 := w65_affine_zero_one_card_le_aux
      (Module.finrank (ZMod ell) B) B 0 (le_refl _)
    rw [hcard] at hle
    exact le_trans hle hle2
  have hclog : Nat.clog 2 (t + 1) ≤ Module.finrank (ZMod ell) B :=
    Nat.clog_le_of_le_pow hcount
  have hfinW : 2 * Module.finrank (ZMod ell) B - 1 ≤
      Module.finrank (ZMod ell) ↥W := by omega
  calc 2 * Nat.clog 2 (t + 1) - 1
      ≤ 2 * Module.finrank (ZMod ell) B - 1 := by omega
    _ ≤ Module.finrank (ZMod ell) ↥W := hfinW

end Sub.S9302
