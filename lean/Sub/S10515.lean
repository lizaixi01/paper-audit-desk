import Audit.A8889

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10515

open Finset Audit.A8889

noncomputable def mat31 (n s : ℕ) (a : ℝ) : Matrix (Fin n) (Fin n) ℝ := fun i j =>
  if i = j then a * (if i.val < s then (n : ℝ) - 1 else (s : ℝ))
  else if i.val < s ∨ j.val < s then 1 - a else 0

noncomputable def diag31 (n s : ℕ) (p q : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal (fun i => if i.val < s then p else q)

noncomputable def U31 (n s : ℕ) (p q : ℝ) : Matrix (Fin n) (Fin 2) ℝ :=
  fun i j => if i.val < s then (if j = 0 then p⁻¹ else 0) else (if j = 0 then 0 else q⁻¹)

noncomputable def V31 (n s : ℕ) (a : ℝ) : Matrix (Fin 2) (Fin n) ℝ :=
  fun i j => if i = 0 ∨ j.val < s then 1-a else 0

theorem det31 {n s : ℕ} (hs : s ≤ n) (p q a : ℝ) :
    (diag31 n s p q).det = p^s * q^(n-s) ∧
    (1 - V31 n s a * U31 n s p q).det =
      1 - s*(1-a)/p - (s:ℝ)*(n-s:ℝ)*(1-a)^2/(p*q) := by
  have hL : (univ.filter fun i : Fin n => i.val < s).card = s := by
    conv_rhs => rw [← Finset.card_range s]
    refine Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_
    · intro i hi
      exact mem_range.mpr (mem_filter.mp hi).2
    · intro i _ j _ hij
      exact Fin.ext hij
    · intro b hb
      have h := mem_range.mp hb
      exact ⟨⟨b, lt_of_lt_of_le h hs⟩, mem_filter.mpr ⟨mem_univ _, h⟩, rfl⟩
  have hR : (univ.filter fun i : Fin n => ¬ i.val < s).card = n-s := by
    have h := Finset.card_filter_add_card_filter_not (s := univ) (fun i : Fin n => i.val < s)
    rw [hL, card_univ, Fintype.card_fin] at h
    omega
  constructor
  · rw [diag31, Matrix.det_diagonal, Finset.prod_ite (p := fun i : Fin n => i.val < s)
        (fun _ => p) (fun _ => q), prod_const, prod_const, hL, hR]
  · have entry (i j : Fin 2) :
        (V31 n s a * U31 n s p q) i j =
          (s:ℝ) * ((1-a) * (if j = 0 then p⁻¹ else 0)) +
          ((n:ℝ)-s) * ((if i = 0 then 1-a else 0) * (if j = 0 then 0 else q⁻¹)) := by
      let x := (1-a) * (if j = 0 then p⁻¹ else 0)
      let y := (if i = 0 then 1-a else 0) * (if j = 0 then 0 else q⁻¹)
      rw [Matrix.mul_apply]
      trans ∑ k : Fin n, if k.val < s then x else y
      · refine Finset.sum_congr rfl ?_
        intro k _
        by_cases hk : k.val < s <;> simp [V31, U31, hk, x, y]
      · rw [Finset.sum_ite (p := fun k : Fin n => k.val < s) (fun _ => x) (fun _ => y),
            sum_const, sum_const, hL, hR, nsmul_eq_mul, nsmul_eq_mul, Nat.cast_sub hs]
    rw [Matrix.det_fin_two]
    simp [Matrix.sub_apply, entry, div_eq_mul_inv, mul_inv_rev]
    ring

theorem decomp31 (n s : ℕ) (a z : ℝ) (hp : z - (n*a-1) ≠ 0) (hq : z - s*a ≠ 0) :
    Matrix.diagonal (fun _ : Fin n => z) - mat31 n s a =
      diag31 n s (z - (n*a-1)) (z - s*a) *
        (1 - U31 n s (z - (n*a-1)) (z - s*a) * V31 n s a) := by
  have cancel (p x y : ℝ) (h : p ≠ 0) : p * (x - p⁻¹ * y) = p * x - y := by
    rw [mul_sub, ← mul_assoc, mul_inv_cancel₀ h, one_mul]
  have neg (p y : ℝ) (h : p ≠ 0) : p * -(p⁻¹ * y) = -y := by
    rw [mul_neg, ← mul_assoc, mul_inv_cancel₀ h, one_mul]
  ext i j
  rw [Matrix.sub_apply, Matrix.diagonal_apply, diag31, Matrix.diagonal_mul,
    Matrix.sub_apply, Matrix.one_apply, Matrix.mul_apply, Fin.sum_univ_two]
  by_cases h : i = j
  · subst j
    by_cases hi : i.val < s <;> simp [mat31, U31, V31, hi, cancel _ _ _ hp] <;> ring
  · by_cases hi : i.val < s <;> by_cases hj : j.val < s <;>
      simp [mat31, U31, V31, h, hi, hj, neg _ _ hp, neg _ _ hq]

-- [REPAIR] IMPLICIT_GUARD: the frozen range 1 ≤ s < n is implicit in the two nonnegative multiplicities. Coincident roots count with multiplicity.
-- [REPAIR] The extra 0 ≤ d is proved, not assumed: the discriminant is a square plus 4*s*(n-s)*(1-a)^2, so the printed real roots are well defined.
open Polynomial in
theorem prove_claim_5 : Audit.A8889.claim_5 := by
  intro n s hs hn a ha hb A b d
  have nd : 0 ≤ d := by
    have gap : (0:ℝ) ≤ (n:ℝ)-s := sub_nonneg.mpr (by exact_mod_cast hn.le)
    have pos : (0:ℝ) ≤ 4*s*((n:ℝ)-s)*(1-a)^2 := by positivity
    unfold d b
    linarith only [pos, sq_nonneg ((n:ℝ)*a+s-1-2*s*a)]
  refine ⟨nd,?_⟩
  apply Polynomial.eq_of_infinite_eval_eq
  apply (Set.Ioi_infinite (max ((n:ℝ)*a-1) ((s:ℝ)*a))).mono
  intro z hz
  have hp : z - (n*a-1) ≠ 0 := sub_ne_zero.mpr (ne_of_gt ((max_lt_iff.mp (Set.mem_Ioi.mp hz)).1))
  have hq : z - s*a ≠ 0 := sub_ne_zero.mpr (ne_of_gt ((max_lt_iff.mp (Set.mem_Ioi.mp hz)).2))
  have fac : (z - (b+Real.sqrt d)/2)*(z - (b-Real.sqrt d)/2) =
      (z - (n*a-1)) * (z - s*a) - s*(1-a)*(z - s*a) - (s:ℝ)*(n-s:ℝ)*(1-a)^2 := by
    have root := Real.sq_sqrt nd
    unfold d b at root ⊢
    linarith only [root]
  have aux (p q : ℝ) (ph : p ≠ 0) (qh : q ≠ 0) :
      p^s * q^(n-s) * (1 - s*(1-a)/p - (s:ℝ)*(n-s:ℝ)*(1-a)^2/(p*q)) =
      p^(s-1) * q^(n-s-1) * (p*q - s*(1-a)*q - (s:ℝ)*(n-s:ℝ)*(1-a)^2) := by
    have eqp : p^s = p^(s-1)*p := by rw [← pow_succ,Nat.sub_add_cancel hs]
    have eqq : q^(n-s) = q^(n-s-1)*q := by rw [← pow_succ,Nat.sub_add_cancel (by omega)]
    rw [eqp,eqq]
    field_simp

  obtain ⟨ed,eu⟩ := det31 hn.le (z - (n*a-1)) (z - s*a) a
  simp only [Set.mem_ofPred_eq, Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_sub,
    Polynomial.eval_X,Polynomial.eval_C,Matrix.eval_charpoly]
  have dec : Matrix.scalar (Fin n) z - A = _ := decomp31 n s a z hp hq
  rw [dec,Matrix.det_mul,Matrix.det_one_sub_mul_comm,ed,eu,aux _ _ hp hq,← fac]
  ring

end Sub.S10515
