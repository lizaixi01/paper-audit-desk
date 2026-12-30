import Mathlib
import Audit.A3782

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S11086

open Audit.A3782 Finset Polynomial
open scoped Classical

theorem laMom {F : Type} [Field F] {n : ℕ} (α : Fin n → F) (ha : Function.Injective α)
    (i : ℕ) (hi : i < n) :
    ∑ j, α j ^ i * uW α j = if i = n - 1 then 1 else 0 := by
  have hd : (X ^ i : F[X]).degree < (univ : Finset (Fin n)).card := by
    simpa using hi
  simpa [uW, div_eq_mul_inv, prod_inv_distrib, coeff_X_pow, eq_comm] using
    (Lagrange.coeff_eq_sum ha.injOn hd).symm

theorem laUniq {F : Type} [Field F] {n : ℕ} (α : Fin n → F) (ha : Function.Injective α)
    (w : Fin n → F)
    (hw : ∀ i : Fin n, ∑ j, α j ^ i.val * w j = if i.val = n-1 then 1 else 0) :
    w = uW α := by
  apply sub_eq_zero.mp
  apply Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero ha
  intro i
  simp only [Pi.sub_apply, mul_comm (_ - _) _, mul_sub, sum_sub_distrib, hw,
    laMom α ha i.val i.isLt, sub_self]

theorem laRoot {F : Type} [Field F] {n : ℕ} (α : Fin n → F) (l : Fin n) :
    α l ^ n + ∑ j ∈ range n, sigmaC α j * α l ^ j = 0 := by
  let p := ∏ i, (X - C (α i))
  have hd : p.natDegree = n := by simp [p]
  have hc (j : ℕ) (hj : j ≤ n) : p.coeff j = sigmaC α j := by
    have h : j ≤ ((univ : Finset (Fin n)).val.map α).card := by simpa using hj
    unfold p
    rw [Finset.prod, ← (X - C ·).comp_def α, ← Multiset.map_map,
      Multiset.prod_X_sub_C_coeff _ h, Finset.esymm_map_val]
    simp [sigmaC]
  have he : p.eval (α l) = 0 := by
    simp only [p, eval_prod, eval_sub, eval_X, eval_C]
    exact Finset.prod_eq_zero (mem_univ l) (sub_self _)
  have hn : p.coeff n = 1 := by simp [hc n le_rfl, sigmaC]
  rw [eval_eq_sum_range, hd, sum_range_succ, hn, one_mul, add_comm] at he
  refine Eq.trans ?_ he
  congr 1
  exact sum_congr rfl fun j hj => by rw [hc j (mem_range.mp hj).le]

theorem laRec {F : Type} [Field F] {n : ℕ} (α : Fin n → F) (ha : Function.Injective α)
    (m : ℕ) (hm : 1 ≤ m) (hmn : m ≤ n) :
    Lsum α m + sigmaC α (n-m) + ∑ j ∈ Ico 1 m, sigmaC α (n-m+j) * Lsum α j = 0 := by
  let f (j : ℕ) := sigmaC α j * ∑ l, α l ^ (j + (m - 1)) * uW α l
  have hsum : Lsum α m + ∑ j ∈ range n, f j = 0 := by
    unfold Lsum f
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm (s := range n), ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun l _ => ?_
    have h := congrArg (fun t => t * (α l ^ (m - 1) * uW α l)) (laRoot α l)
    rw [add_mul, Finset.sum_mul, zero_mul] at h
    rw [show n - 1 + m = n + (m - 1) by omega, pow_add, mul_comm (uW α l), mul_assoc]
    refine Eq.trans ?_ h
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [pow_add, mul_assoc]
  have hlow : ∑ j ∈ range (n - m), f j = 0 := by
    refine Finset.sum_eq_zero fun j hj => ?_
    have hj' := Finset.mem_range.mp hj
    unfold f
    rw [laMom α ha _ (by omega), ite_eq_right (by omega), mul_zero]
  have hmid : f (n - m + 0) = sigmaC α (n - m) := by
    unfold f
    rw [Nat.add_zero, show n - m + (m - 1) = n - 1 by omega,
      laMom α ha _ (by omega), ite_eq_left rfl, mul_one]
  have hhigh : ∑ j ∈ Ico 1 m, f (n - m + j) =
      ∑ j ∈ Ico 1 m, sigmaC α (n - m + j) * Lsum α j := by
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold f Lsum
    rw [show n - m + j + (m - 1) = n - 1 + j by omega]
    simp_rw [mul_comm _ (uW α _)]
  have hsplit := Finset.sum_range_add f (n - m) m
  rw [Nat.sub_add_cancel hmn, hlow, zero_add, Finset.sum_range_eq_add_Ico _ (show 0 < m by omega),
    hmid, hhigh] at hsplit
  rw [hsplit, ← add_assoc] at hsum
  exact hsum

-- [REPAIR] L87, L238-250: n is positive and the evaluation points are distinct. Otherwise the last row or the inverse differences in the formula would be undefined.
-- [REPAIR] L241-249: the row and column indices use Fin n starting at zero. The last coordinate is n-1.
theorem prove_claim_3 : claim_3 := by
  intro F _ _ n _ α ha
  exact ⟨fun i => laMom α ha i.val i.isLt, laUniq α ha⟩

theorem laInitial {F : Type} [Field F] {n : ℕ} (α : Fin n → F) (ha : Function.Injective α)
    {b : ℕ} (hb : b ≤ n) :
    (∀ i, 1 ≤ i → i ≤ b → Lsum α i = 0) ↔
    (∀ i, 1 ≤ i → i ≤ b → sigmaC α (n-i) = 0) := by
  constructor
  · intro h i hi hib
    have hr := laRec α ha i hi (hib.trans hb)
    rw [h i hi hib, zero_add, sum_eq_zero, add_zero] at hr
    · exact hr
    · intro j hj
      obtain ⟨hj,hji⟩ := mem_Ico.mp hj
      rw [h j hj (hji.le.trans hib), mul_zero]
  · intro h i hi hib
    have hr := laRec α ha i hi (hib.trans hb)
    rw [h i hi hib, add_zero, sum_eq_zero, add_zero] at hr
    · exact hr
    · intro j hj
      obtain ⟨hj,hji⟩ := mem_Ico.mp hj
      rw [show n-i+j = n-(i-j) by omega, h _ (by omega) (by omega), zero_mul]

-- [REPAIR] L522-527: sigma is defined only at indices 0 through n-1. We spell out 2s-1 ≤ n for the final expression. laInitial proves part (1) separately as soon as s-1 ≤ n.
-- [REPAIR] L87, L522: the nodes are distinct as required by the inverse differences. L552 uses a for sigma. The positive m of L522 indexes the definition of L, not an extra restriction.
-- [REPAIR] L540-545: keep the constant coefficient in the full sum. It contributes when m=n. The proof covers this boundary.
theorem prove_claim_5 : claim_5 := by
  intro F _ _ n α ha s hs hsn
  have he := laInitial α ha (b:=s-1) (by omega)
  refine ⟨he,fun h => ?_⟩
  have hr := laRec α ha (2*s-1) (by omega) hsn
  rw [sum_eq_zero,add_zero] at hr
  · exact eq_neg_of_add_eq_zero_left hr
  · intro j hj
    obtain ⟨hj,hji⟩ := mem_Ico.mp hj
    by_cases hs' : j < s
    · rw [h j hj (by omega),mul_zero]
    · rw [show n-(2*s-1)+j = n-(2*s-1-j) by omega,
        he.mp h _ (by omega) (by omega), zero_mul]

end Sub.S11086
