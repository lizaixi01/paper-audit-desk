import Mathlib
import Audit.A2402

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8127

open Audit.A2402

open Finset Matrix Polynomial

variable {t : ℕ}

private def U (s : Fin t → ℕ) : Matrix (Vertex s) (Fin t) ℝ :=
  Matrix.of fun a i => if a.1 = i then 1 else 0

private def V (s : Fin t → ℕ) : Matrix (Fin t) (Vertex s) ℝ :=
  Matrix.of fun i b => if i = b.1 then 4 else 1

private lemma big (s : Fin t → ℕ) (x : ℝ) :
    distancePencil s x = scalar (Vertex s) (x+4) - U s * V s := by
  ext a b
  simp only [distancePencil, Matrix.sub_apply, scalar_apply, diagonal_apply, Matrix.mul_apply, U, V, of_apply,
    ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ,ite_true]
  rcases eq_or_ne a b with rfl|hne
  · simp
  by_cases he : a.1=b.1 <;> simp [he,hne]

private lemma small (s : Fin t → ℕ) (i j : Fin t) :
    (V s * U s) i j = (if i=j then (3:ℝ) * s i else 0) + s j := by
  rw [Matrix.mul_apply,Fintype.sum_sigma]
  rw [sum_eq_single j]
  · change (∑ _y : Fin (s j), (if i=j then (4:ℝ) else 1) * (if j=j then (1:ℝ) else 0)) = _
    rw [Finset.sum_const]
    rcases eq_or_ne i j with rfl|hne
    · simp; ring
    simp [hne]
  · intro a _ h
    exact sum_eq_zero fun x _ => by simp [U,h]
  simp

private lemma compress (s : Fin t → ℕ) (hs : ∀ i, 0 < s i) :
    (U s * V s).charpoly =
      Polynomial.X ^ ((∑ i, s i) - t) * (V s * U s).charpoly := by
  have hle : t ≤ ∑ i, s i := by
    simpa using Finset.sum_le_sum (s := univ) (f := fun _ => 1) (g := s) (fun i _ => hs i)
  have hc : Fintype.card (Vertex s) = ∑ i, s i := by
    simp [Vertex, Fintype.card_sigma]
  have hh := Matrix.charpoly_mul_comm' (U s) (V s)
  rw [Fintype.card_fin,hc] at hh
  apply mul_left_cancel₀ (pow_ne_zero t (Polynomial.X_ne_zero (R := ℝ)))
  rw [← mul_assoc,←pow_add,Nat.add_sub_of_le hle]
  exact hh

private noncomputable def qPoly (s : Fin t → ℕ) :=
  (∏ i, (Polynomial.X - Polynomial.C (3 * (s i:ℝ)))) -
    ∑ i, Polynomial.C (s i:ℝ) *
      ∏ j ∈ univ.erase i, (Polynomial.X - Polynomial.C (3 * (s j:ℝ)))

private lemma eval_q (s : Fin t → ℕ) (x : ℝ) :
    (qPoly s).eval x = (∏ i, (x-3*(s i:ℝ))) -
      ∑ i, (s i:ℝ) * ∏ j ∈ univ.erase i, (x-3*(s j:ℝ)) := by
  simp [qPoly,Polynomial.eval_prod,Polynomial.eval_finsetSum]

private lemma away (s : Fin t → ℕ) (x : ℝ) (h : ∀ i, x ≠ 3 * (s i:ℝ)) :
    (V s * U s).charpoly.eval x = (qPoly s).eval x := by
  let d := fun i => x-3*(s i:ℝ)
  let a := fun i => -(d i)⁻¹
  let b := fun i => (s i:ℝ)
  have hd (i) : d i ≠ 0 := sub_ne_zero.mpr (h i)
  have he : scalar (Fin t) x - V s * U s =
      Matrix.diagonal d * (1 + replicateCol Unit a * replicateRow Unit b) := by
    ext i j
    rw [Matrix.sub_apply,small,Matrix.diagonal_mul, Matrix.add_apply,Matrix.mul_apply,
      Fintype.sum_unique,Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.one_apply]
    change _ = d i * ((if i=j then (1:ℝ) else 0) + a i * b j)
    dsimp only [a,b]
    rw [mul_add, ← mul_assoc (d i), mul_neg, mul_inv_cancel₀ (hd i)]
    unfold d
    rcases eq_or_ne i j with rfl|hn <;> simp [*] <;> ring
  rw [Matrix.eval_charpoly,he,Matrix.det_mul,Matrix.det_diagonal,
    Matrix.det_one_add_replicateCol_mul_replicateRow,eval_q,mul_add,mul_one,dotProduct,Finset.mul_sum]
  change (∏ i, d i) + _ = (∏ i, d i) - ∑ i, b i * ∏ j ∈ univ.erase i, d j
  rw [sub_eq_add_neg,←sum_neg_distrib]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [← mul_prod_erase _ _ (mem_univ i)]
  dsimp only [a]
  have hi := hd i
  field_simp

private lemma rank_one_polynomial (s : Fin t → ℕ) :
    (V s * U s).charpoly = qPoly s := by
  apply Polynomial.eq_of_infinite_eval_eq
  have hf := Set.finite_range (fun i => 3 * (s i:ℝ))
  apply hf.infinite_compl.mono
  intro x hx
  exact away s x (fun i he => hx ⟨i,he.symm⟩)

theorem prove_claim_1 : Audit.A2402.claim_1 := by
  intro t s _ hs x
  rw [big,← Matrix.eval_charpoly,compress s hs,rank_one_polynomial,
    Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_X,eval_q]
  rfl

end Sub.S8127
