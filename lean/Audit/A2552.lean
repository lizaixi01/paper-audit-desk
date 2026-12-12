import Mathlib

set_option autoImplicit false

namespace Audit.A2552

open scoped BigOperators

open Matrix

/- 完全二部图 K(m,n) 的邻接矩阵：左侧 m 个顶点，右侧 n 个顶点。 -/
def bipAdj (m n : ℕ) : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ :=
  fun i j => match i, j with
  | Sum.inl _, Sum.inr _ => 1
  | Sum.inr _, Sum.inl _ => 1
  | _, _ => 0

/- lam 是矩阵 M 的特征值：存在非零向量 v 满足 M v = lam v。 -/
def hasEigenvalue {ι : Type} [Fintype ι] (M : Matrix ι ι ℝ) (lam : ℝ) : Prop :=
  ∃ v : ι → ℝ, v ≠ 0 ∧ M.mulVec v = lam • v

/- Lemma 4.4：完全 (c,d)-二正则图的非平凡特征值都是零。 -/
def claim_1 : Prop :=
  ∀ m n : ℕ, ∀ lam : ℝ,
    hasEigenvalue (bipAdj m n) lam →
    lam ≠ Real.sqrt ((m : ℝ) * (n : ℝ)) →
    lam ≠ -Real.sqrt ((m : ℝ) * (n : ℝ)) →
    lam = 0

theorem prove_claim_1 : claim_1 := by
  classical
  intro m n lam hv hpos hneg
  rcases hv with ⟨v, hvne, hE⟩
  by_cases hlam : lam = 0
  · exact hlam
  exfalso
  let L : Fin m → ℝ := fun i => v (Sum.inl i)
  let R : Fin n → ℝ := fun j => v (Sum.inr j)
  let sL : ℝ := ∑ i, L i
  let sR : ℝ := ∑ j, R j
  have hL : ∀ i : Fin m, lam * L i = sR := by
    intro i
    have hi := congrFun hE (Sum.inl i)
    simpa [bipAdj, Matrix.mulVec, dotProduct, L, R, sR] using hi.symm
  have hR : ∀ j : Fin n, lam * R j = sL := by
    intro j
    have hj := congrFun hE (Sum.inr j)
    simpa [bipAdj, Matrix.mulVec, dotProduct, L, R, sL] using hj.symm
  have hsumL : lam * sL = (m : ℝ) * sR := by
    calc
      lam * sL = ∑ i, lam * L i := by simp [sL, Finset.mul_sum]
      _ = ∑ i : Fin m, sR := by
        apply Finset.sum_congr rfl
        intro i hi
        exact hL i
      _ = (m : ℝ) * sR := by simp
  have hsumR : lam * sR = (n : ℝ) * sL := by
    calc
      lam * sR = ∑ j, lam * R j := by simp [sR, Finset.mul_sum]
      _ = ∑ j : Fin n, sL := by
        apply Finset.sum_congr rfl
        intro j hj
        exact hR j
      _ = (n : ℝ) * sL := by simp
  have hsL : sL ≠ 0 := by
    intro hs
    have hsR : sR = 0 := by
      have hz : lam * sR = 0 := by
        simpa [hs] using hsumR
      exact (mul_eq_zero.mp hz).resolve_left hlam
    have hLzero : ∀ i : Fin m, L i = 0 := by
      intro i
      have hz : lam * L i = 0 := by simpa [hsR] using hL i
      exact (mul_eq_zero.mp hz).resolve_left hlam
    have hvzero : v = 0 := by
      funext x
      cases x with
      | inl i => simpa [L] using hLzero i
      | inr j =>
        have hz : lam * R j = 0 := by simpa [hs] using hR j
        simpa [R] using (mul_eq_zero.mp hz).resolve_left hlam
    exact hvne hvzero
  have hsqmul : lam ^ 2 * sL = ((m : ℝ) * (n : ℝ)) * sL := by
    calc
      lam ^ 2 * sL = lam * (lam * sL) := by ring
      _ = lam * ((m : ℝ) * sR) := by rw [hsumL]
      _ = (m : ℝ) * (lam * sR) := by ring
      _ = (m : ℝ) * ((n : ℝ) * sL) := by rw [hsumR]
      _ = ((m : ℝ) * (n : ℝ)) * sL := by ring
  have hsq : lam ^ 2 = (m : ℝ) * (n : ℝ) := mul_right_cancel₀ hsL hsqmul
  have hmn : 0 ≤ (m : ℝ) * (n : ℝ) :=
    mul_nonneg (Nat.cast_nonneg m) (Nat.cast_nonneg n)
  have hssqrt : (Real.sqrt ((m : ℝ) * (n : ℝ))) ^ 2 = (m : ℝ) * (n : ℝ) :=
    Real.sq_sqrt hmn
  have hor : lam = Real.sqrt ((m : ℝ) * (n : ℝ)) ∨
      lam = -Real.sqrt ((m : ℝ) * (n : ℝ)) := by
    exact sq_eq_sq_iff_eq_or_eq_neg.mp (by rw [hsq, hssqrt])
  cases hor with
  | inl hp => exact hpos hp
  | inr hn => exact hneg hn

end Audit.A2552
