import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A7441

open Finset SimpleGraph

noncomputable def paAdjMatrix {n : ℕ} (G : SimpleGraph (Fin n)) :
    Matrix (Fin n) (Fin n) ℤ := by
  classical
  exact fun i j => if G.Adj i j then 1 else 0

lemma paOrthogonalInt {n : ℕ} (P : Matrix (Fin n) (Fin n) ℤ)
    (h : Matrix.transpose (P.map (Int.cast : ℤ → ℝ)) *
          (P.map (Int.cast : ℤ → ℝ)) = 1) :
    Matrix.transpose P * P = 1 := by
  classical
  ext i j
  apply Int.cast_injective (α := ℝ)
  have h1 : (((Matrix.transpose P * P) i j : ℤ) : ℝ) =
      ((Matrix.transpose (P.map (Int.cast : ℤ → ℝ)) *
        (P.map (Int.cast : ℤ → ℝ))) i j) := by
    simp [Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply,
      Int.cast_sum, Int.cast_mul]
  have hh := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M i j) h
  rw [h1, hh]
  by_cases hij : i = j
  · subst hij
    simp
  · simp [hij]

lemma paIntVecOne {n : ℕ} (x : Fin n → ℤ) (h : ∑ i, x i ^ 2 = 1) :
    ∃ i, x i ^ 2 = 1 ∧ ∀ j ≠ i, x j = 0 := by
  classical
  let S : Finset (Fin n) := Finset.univ.filter (fun i => x i ≠ 0)
  have hSle : (S.card : ℤ) ≤ ∑ i, x i ^ 2 := by
    calc
      (S.card : ℤ) = ∑ i ∈ S, (1 : ℤ) := by
        rw [Finset.card_eq_sum_ones]
        norm_num
      _ ≤ ∑ i ∈ S, x i ^ 2 := by
            refine Finset.sum_le_sum ?_
            intro i hi
            have hne : x i ≠ 0 := (Finset.mem_filter.1 hi).2
            have hpos : 0 < x i ^ 2 := sq_pos_of_ne_zero hne
            omega
      _ = ∑ i : Fin n, x i ^ 2 := by
            refine Finset.sum_subset ?_ ?_
            · intro i hi
              simp at hi ⊢
            · intro i hi hnot
              have hxi : x i = 0 := by
                by_contra hne
                exact hnot (by simp [S, hne])
              simp [hxi]
  have hSne : S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have hzero : ∑ i, x i ^ 2 = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      have hxi : x i = 0 := by
        by_contra hne
        have : i ∈ S := by simp [S, hne]
        rw [h] at this
        simp at this
      simp [hxi]
    omega
  have hSpos : 0 < S.card := Finset.card_pos.2 hSne
  have hSle1 : (S.card : ℤ) ≤ 1 := by simpa [h] using hSle
  have hScard : S.card = 1 := by omega
  obtain ⟨i, hi⟩ := Finset.card_eq_one.1 hScard
  have hsum_i : ∑ j, x j ^ 2 = x i ^ 2 := by
    refine Finset.sum_eq_single i ?_ ?_
    · intro j hj hji
      have hxj : x j = 0 := by
        by_contra hne
        have hjS : j ∈ S := by simp [S, hne]
        rw [hi] at hjS
        simp at hjS
        exact hji hjS
      simp [hxj]
    · intro hiS
      exact absurd (Finset.mem_univ i) hiS
  refine ⟨i, ?_, ?_⟩
  · rw [← hsum_i]
    exact h
  · intro j hji
    by_contra hne
    have hjS : j ∈ S := by simp [S, hne]
    rw [hi] at hjS
    simp at hjS
    exact hji hjS

lemma paAdjMatrix_eq_one_iff {n : ℕ} (G : SimpleGraph (Fin n)) (i j : Fin n) :
    paAdjMatrix G i j = 1 ↔ G.Adj i j := by
  classical
  unfold paAdjMatrix
  by_cases h : G.Adj i j <;> simp [h]

/-- Lemma 4.1 of the paper: an integer orthogonal matrix conjugating two adjacency
matrices gives a graph isomorphism. -/
def claim_1 : Prop :=
  ∀ (n : ℕ) (G G₁ : SimpleGraph (Fin n)) (P : Matrix (Fin n) (Fin n) ℤ),
    Matrix.transpose (P.map (Int.cast : ℤ → ℝ)) *
      (P.map (Int.cast : ℤ → ℝ)) = 1 →
    IsUnit P.det →
    Matrix.transpose P * paAdjMatrix G * P = paAdjMatrix G₁ →
    ∃ e : Equiv.Perm (Fin n), ∀ i j, G.Adj i j ↔ G₁.Adj (e i) (e j)

theorem prove_claim_1 : claim_1 := by
  intro n G G₁ P horth _hGL hAP
  classical
  have hP : Matrix.transpose P * P = 1 := paOrthogonalInt P horth
  let A : Matrix (Fin n) (Fin n) ℤ := paAdjMatrix G
  let A₁ : Matrix (Fin n) (Fin n) ℤ := paAdjMatrix G₁
  have hAP' : Matrix.transpose P * A * P = A₁ := by
    simpa [A, A₁] using hAP
  have hdiag (j : Fin n) : ∑ i, P i j ^ 2 = 1 := by
    have h := congrArg (fun M : Matrix (Fin n) (Fin n) ℤ => M j j) hP
    simpa [Matrix.mul_apply, Matrix.transpose_apply, pow_two] using h
  have hcol (j : Fin n) : ∃ i, P i j ^ 2 = 1 ∧ ∀ k ≠ i, P k j = 0 :=
    paIntVecOne (fun i => P i j) (hdiag j)
  let σ : Fin n → Fin n := fun j => Classical.choose (hcol j)
  have hσ (j : Fin n) : P (σ j) j ^ 2 = 1 ∧ ∀ k ≠ σ j, P k j = 0 :=
    Classical.choose_spec (hcol j)
  have hzero (j : Fin n) {k : Fin n} (hk : k ≠ σ j) : P k j = 0 := (hσ j).2 k hk
  have hσnz (j : Fin n) : P (σ j) j ≠ 0 := by
    intro h
    have := (hσ j).1
    rw [h] at this
    norm_num at this
  have hσinj : Function.Injective σ := by
    intro j k hjk
    by_contra hne
    have hoff : (Matrix.transpose P * P) j k = 0 := by
      have h := congrArg (fun M : Matrix (Fin n) (Fin n) ℤ => M j k) hP
      simpa [hne] using h
    have hsum : ∑ i, P i j * P i k = 0 := by
      simpa [Matrix.mul_apply, Matrix.transpose_apply] using hoff
    have hsingle : ∑ i, P i j * P i k = P (σ j) j * P (σ j) k := by
      refine Finset.sum_eq_single (σ j) ?_ ?_
      · intro i _ hne_i
        rw [hzero j hne_i]
        simp
      · intro hi
        exact absurd (Finset.mem_univ (σ j)) hi
    have hprod : P (σ j) j * P (σ j) k ≠ 0 := by
      refine mul_ne_zero (hσnz j) ?_
      have hk0 : P (σ k) k ≠ 0 := hσnz k
      simpa [hjk] using hk0
    rw [hsingle] at hsum
    exact hprod hsum
  have hσbij : Function.Bijective σ := hσinj.bijective_of_finite
  let eσ : Equiv.Perm (Fin n) := Equiv.ofBijective σ hσbij
  have hentry (i j : Fin n) :
      A₁ i j = P (σ i) i * A (σ i) (σ j) * P (σ j) j := by
    have h := congrArg (fun M : Matrix (Fin n) (Fin n) ℤ => M i j) hAP'
    rw [← h]
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    have houter : (∑ k, (∑ l, P l i * A l k) * P k j) =
        (∑ l, P l i * A l (σ j)) * P (σ j) j := by
      refine Finset.sum_eq_single (σ j) ?_ ?_
      · intro k _ hne
        simp [hzero j hne]
      · intro hk
        exact absurd (Finset.mem_univ (σ j)) hk
    have hinner : (∑ l, P l i * A l (σ j)) = P (σ i) i * A (σ i) (σ j) := by
      refine Finset.sum_eq_single (σ i) ?_ ?_
      · intro l _ hne
        simp [hzero i hne]
      · intro hi
        exact absurd (Finset.mem_univ (σ i)) hi
    rw [houter, hinner]
  have hperm (i j : Fin n) : A₁ i j = A (σ i) (σ j) := by
    rw [hentry i j]
    by_cases h : G.Adj (σ i) (σ j)
    · have hA : A (σ i) (σ j) = 1 := by simp [A, paAdjMatrix, h]
      rw [hA, mul_one]
      have hpi : P (σ i) i = 1 ∨ P (σ i) i = -1 := by
        simpa using (sq_eq_one_iff (a := P (σ i) i)).1 (hσ i).1
      have hpj : P (σ j) j = 1 ∨ P (σ j) j = -1 := by
        simpa using (sq_eq_one_iff (a := P (σ j) j)).1 (hσ j).1
      have hprod : P (σ i) i * P (σ j) j = 1 ∨
          P (σ i) i * P (σ j) j = -1 := by
        rcases hpi with hi | hi <;> rcases hpj with hj | hj <;> simp [hi, hj]
      rcases hprod with hp | hp
      · exact hp
      · exfalso
        have hA1 : A₁ i j = 0 ∨ A₁ i j = 1 := by
          by_cases hji : G₁.Adj i j
          · right; simp [A₁, paAdjMatrix, hji]
          · left; simp [A₁, paAdjMatrix, hji]
        have : A₁ i j = -1 := by
          rw [hentry i j, hA, mul_one, hp]
        rcases hA1 with h0 | h1 <;> omega
    · have hA : A (σ i) (σ j) = 0 := by simp [A, paAdjMatrix, h]
      rw [hA]
      simp
  refine ⟨eσ.symm, ?_⟩
  intro i j
  have hσe (i : Fin n) : σ (eσ.symm i) = i := by
    change eσ (eσ.symm i) = i
    exact eσ.apply_symm_apply i
  have hperm' : A₁ (eσ.symm i) (eσ.symm j) = A i j := by
    rw [hperm]
    simp [hσe]
  constructor
  · intro hij
    have hA : A i j = 1 := (paAdjMatrix_eq_one_iff G i j).2 hij
    have hA1 : A₁ (eσ.symm i) (eσ.symm j) = 1 := by rw [hperm', hA]
    exact (paAdjMatrix_eq_one_iff G₁ _ _).1 hA1
  · intro hij
    have hA1 : A₁ (eσ.symm i) (eσ.symm j) = 1 :=
      (paAdjMatrix_eq_one_iff G₁ _ _).2 hij
    have hA : A i j = 1 := by rw [← hperm', hA1]
    exact (paAdjMatrix_eq_one_iff G i j).1 hA

end Audit.A7441
