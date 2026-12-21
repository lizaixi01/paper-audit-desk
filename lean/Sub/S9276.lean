import Mathlib
import Audit.A2498

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9276

open Finset Polynomial Audit.A2498
noncomputable def auxOm (s : ZMod 3) : ℂ := zeta 3 ^ s.val
def auxWt {m : ℕ} (x : Fin m → ZMod 3) : ℕ := (Finset.univ.filter (fun j : Fin m => x j ≠ 0)).card
lemma aux_zeta_sum : 1 + zeta 3 + (zeta 3) ^ 2 = 0 := by
  have h := (Complex.isPrimitiveRoot_exp 3 (by norm_num)).geom_sum_eq_zero (by norm_num)
  have hz : zeta 3 = Complex.exp (2 * Real.pi * Complex.I / (3 : ℕ)) := by
    unfold zeta; norm_num
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at h; rw [hz]; linear_combination h
lemma aux_cases (s : ZMod 3) : s = 0 ∨ s = 1 ∨ s = 2 := by decide +revert
lemma aux_om_zero : auxOm 0 = 1 := rfl
lemma aux_om_one : auxOm 1 = zeta 3 := by
  unfold auxOm; rw [show (1 : ZMod 3).val = 1 from by decide, pow_one]
lemma aux_om_two : auxOm 2 = (zeta 3) ^ 2 := by
  unfold auxOm; rw [show (2 : ZMod 3).val = 2 from by decide]
lemma aux_om_add (s t : ZMod 3) : auxOm (s + t) = auxOm s * auxOm t := by
  have hord : orderOf (zeta 3) = 3 := by
    have h := (Complex.isPrimitiveRoot_exp 3 (by norm_num)).eq_orderOf.symm
    have hz : zeta 3 = Complex.exp (2 * Real.pi * Complex.I / (3 : ℕ)) := by
      unfold zeta; norm_num
    rw [hz]; exact h
  unfold auxOm
  have hmod : (s.val + t.val) % 3 = (s.val + t.val) % orderOf (zeta 3) := by rw [hord]
  rw [ZMod.val_add, hmod, pow_mod_orderOf, pow_add]
lemma aux_om_pair (s : ZMod 3) :
    auxOm s + auxOm (2 * s) = if s = 0 then 2 else -1 := by
  rcases aux_cases s with rfl | rfl | rfl <;>
    simp only [show (2 : ZMod 3) * 0 = 0 from by decide, show (2 : ZMod 3) * 1 = 2 from by decide, show (2 : ZMod 3) * 2 = 1 from by decide, aux_om_zero, aux_om_one, aux_om_two,
      if_neg (show (1 : ZMod 3) ≠ 0 by decide),
      if_neg (show (2 : ZMod 3) ≠ 0 by decide),
      if_pos (show (0 : ZMod 3) = 0 from rfl)] <;> norm_num
  all_goals linear_combination aux_zeta_sum
lemma aux_ind (s : ZMod 3) :
    (if s ≠ 0 then (1 : ℂ) else 0) = 1 - (1 + auxOm s + auxOm (2 * s)) / 3 := by
  rcases aux_cases s with rfl | rfl | rfl <;>
    simp only [show (2 : ZMod 3) * 0 = 0 from by decide, show (2 : ZMod 3) * 1 = 2 from by decide, show (2 : ZMod 3) * 2 = 1 from by decide, aux_om_zero, aux_om_one, aux_om_two,
      if_pos (show (1 : ZMod 3) ≠ 0 by decide),
      if_pos (show (2 : ZMod 3) ≠ 0 by decide),
      if_neg (show ¬ ((0 : ZMod 3) ≠ 0) by decide)] <;> norm_num
  all_goals linear_combination aux_zeta_sum / 3
lemma aux_sum_zmod3 {β : Type} [AddCommMonoid β] (G : ZMod 3 → β) :
    ∑ u : ZMod 3, G u = G 0 + G 1 + G 2 := by
  have h : (Finset.univ : Finset (ZMod 3)) = {0, 1, 2} := by decide
  rw [h, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton, add_assoc]
lemma aux_om_sum_finset {ι : Type} [DecidableEq ι] (s : Finset ι) (f : ι → ZMod 3) :
    auxOm (∑ j ∈ s, f j) = ∏ j ∈ s, auxOm (f j) := by
  induction s using Finset.induction with
  | empty => simp [aux_om_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, aux_om_add, ih]
lemma aux_om_dot {m : ℕ} (w x : Fin m → ZMod 3) :
    auxOm (dotProd3 w x) = ∏ j : Fin m, auxOm (w j * x j) :=
  aux_om_sum_finset Finset.univ (fun j => w j * x j)
lemma aux_coeff_one_add (c : ℂ) (n k : ℕ) :
    ((1 + Polynomial.C c * Polynomial.X) ^ n).coeff k = (n.choose k : ℂ) * c ^ k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp
    | succ k => simp [Polynomial.coeff_one]
  | succ n ih =>
    have hmul : (1 + Polynomial.C c * Polynomial.X) ^ (n + 1) = (1 + Polynomial.C c * Polynomial.X) ^ n + Polynomial.C c * Polynomial.X * (1 + Polynomial.C c * Polynomial.X) ^ n := by
      rw [pow_succ]; ring
    rw [hmul, Polynomial.coeff_add, ih]; cases k with
    | zero => simp
    | succ k =>
      have h1 : (Polynomial.C c * Polynomial.X * (1 + Polynomial.C c * Polynomial.X) ^ n).coeff (k + 1) = c * ((1 + Polynomial.C c * Polynomial.X) ^ n).coeff k := by
        rw [mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul]
      rw [h1, ih, Nat.choose_succ_succ]; push_cast; ring
lemma aux_kraw_zero (t m : ℕ) :
    krawtchouk 3 t 0 m = 2 ^ t * (m.choose t : ℤ) := by
  unfold krawtchouk; rw [Finset.sum_eq_single 0]
  · simp
  · intro j _ hj
    simp [Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hj)]
  · simp
lemma aux_kraw_zero_t (i m : ℕ) : krawtchouk 3 0 i m = 1 := by
  unfold krawtchouk; simp
lemma aux_lloyd_Icc (k i m : ℕ) :
    ((lloyd 3 k i m : ℤ) : ℂ) - 1 = ∑ t ∈ Finset.Icc 1 k, (krawtchouk 3 t i m : ℂ) := by
  have hIcc : ∑ t ∈ Finset.Icc 1 k, (krawtchouk 3 t i m : ℂ) = ∑ t ∈ Finset.range k, (krawtchouk 3 (t + 1) i m : ℂ) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ]
      by_cases hk : k = 0
      · subst hk; simp
      · rw [Finset.sum_Icc_succ_top (by omega), ih]
  unfold lloyd; rw [Finset.sum_range_succ', aux_kraw_zero_t, hIcc]; push_cast; ring
lemma aux_coeff_om {m : ℕ} (w : Fin m → ZMod 3) (t : ℕ) :
    ∑ x ∈ Finset.univ.filter (fun x : Fin m → ZMod 3 => auxWt x = t), auxOm (dotProd3 w x) = (krawtchouk 3 t (auxWt w) m : ℂ) := by
  classical
  have hfactor : ∀ j : Fin m, (1 + Polynomial.C (if w j = 0 then (2 : ℂ) else -1) * Polynomial.X) = ∑ a : ZMod 3, Polynomial.C (auxOm (w j * a)) * Polynomial.X ^ (if a ≠ 0 then 1 else 0) := by
    intro j
    rw [show (∑ a : ZMod 3, Polynomial.C (auxOm (w j * a)) * Polynomial.X ^ (if a ≠ 0 then 1 else 0)) = Polynomial.C (auxOm (w j * 0)) * Polynomial.X ^ (if (0 : ZMod 3) ≠ 0 then 1 else 0)
          + Polynomial.C (auxOm (w j * 1)) * Polynomial.X ^ (if (1 : ZMod 3) ≠ 0 then 1 else 0)
          + Polynomial.C (auxOm (w j * 2)) * Polynomial.X ^ (if (2 : ZMod 3) ≠ 0 then 1 else 0)
        from aux_sum_zmod3 _]
    by_cases hw : w j = 0
    · simp [hw, aux_om_zero, show (1 : ZMod 3) ≠ 0 by decide, show (2 : ZMod 3) ≠ 0 by decide, ← Polynomial.C_add]
      simp only [map_ofNat Polynomial.C]; ring
    · have h2 : w j * 2 = 2 * w j := by ring
      rw [if_neg hw]
      simp only [mul_zero, mul_one, h2, aux_om_zero, if_neg (show ¬ ((0 : ZMod 3) ≠ 0) by decide), if_pos (show (1 : ZMod 3) ≠ 0 by decide), if_pos (show (2 : ZMod 3) ≠ 0 by decide),
        pow_zero, pow_one, Polynomial.C_1, one_mul]
      rw [add_assoc, ← add_mul, ← Polynomial.C_add, aux_om_pair, if_neg hw]
  have hpoly : (∑ x : Fin m → ZMod 3, Polynomial.C (auxOm (dotProd3 w x)) * Polynomial.X ^ (auxWt x)) = (1 + Polynomial.C (-1) * Polynomial.X) ^ (auxWt w)
        * (1 + Polynomial.C 2 * Polynomial.X) ^ (m - auxWt w) := by
    calc (∑ x : Fin m → ZMod 3, Polynomial.C (auxOm (dotProd3 w x)) * Polynomial.X ^ (auxWt x)) = ∏ j : Fin m, ∑ a : ZMod 3, Polynomial.C (auxOm (w j * a))
            * Polynomial.X ^ (if a ≠ 0 then 1 else 0) := by
          rw [Fintype.prod_sum]; apply Finset.sum_congr rfl; intro x _; rw [Finset.prod_mul_distrib, ← map_prod, Finset.prod_pow_eq_pow_sum, ← aux_om_dot]; congr 2; unfold auxWt
          rw [Finset.card_filter]
      _ = ∏ j : Fin m, (1 + Polynomial.C (if w j = 0 then (2 : ℂ) else -1) * Polynomial.X) := Finset.prod_congr rfl (fun j _ => (hfactor j).symm)
      _ = (∏ j ∈ Finset.univ.filter (fun j : Fin m => w j ≠ 0), (1 + Polynomial.C (-1) * Polynomial.X)) * ∏ j ∈ Finset.univ.filter (fun j : Fin m => ¬ w j ≠ 0),
            (1 + Polynomial.C 2 * Polynomial.X) := by
          rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j : Fin m => w j ≠ 0) (fun j => 1 + Polynomial.C (if w j = 0 then (2 : ℂ) else -1) * Polynomial.X)]; congr 1
          · apply Finset.prod_congr rfl
            intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj; rw [if_neg hj]
          · apply Finset.prod_congr rfl
            intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hj; rw [if_pos hj]
      _ = (1 + Polynomial.C (-1) * Polynomial.X) ^ (auxWt w) * (1 + Polynomial.C 2 * Polynomial.X) ^ (m - auxWt w) := by
          have hcard : (Finset.univ.filter (fun j : Fin m => ¬ w j ≠ 0)).card = m - auxWt w := by
            have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin m))) (fun j : Fin m => w j ≠ 0)
            simp only [Finset.card_univ, Fintype.card_fin] at h; unfold auxWt; omega
          rw [Finset.prod_const, Finset.prod_const, hcard]; rfl
  have hcoeff := congrArg (fun p : ℂ[X] => p.coeff t) hpoly
  rw [Polynomial.finsetSum_coeff] at hcoeff; simp only [Polynomial.coeff_C_mul_X_pow] at hcoeff; rw [Polynomial.coeff_mul] at hcoeff
  have hanti : (∑ ij ∈ Finset.HasAntidiagonal.antidiagonal t, ((1 + Polynomial.C (-1 : ℂ) * Polynomial.X) ^ (auxWt w)).coeff ij.1
          * ((1 + Polynomial.C (2 : ℂ) * Polynomial.X) ^ (m - auxWt w)).coeff ij.2)
      = ∑ j ∈ Finset.range (t + 1), ((1 + Polynomial.C (-1 : ℂ) * Polynomial.X) ^ (auxWt w)).coeff j * ((1 + Polynomial.C (2 : ℂ) * Polynomial.X) ^ (m - auxWt w)).coeff (t - j) :=
    Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b => ((1 + Polynomial.C (-1 : ℂ) * Polynomial.X) ^ (auxWt w)).coeff a * ((1 + Polynomial.C (2 : ℂ) * Polynomial.X) ^ (m - auxWt w)).coeff b) t
  rw [hanti] at hcoeff; simp only [aux_coeff_one_add] at hcoeff
  calc ∑ x ∈ Finset.univ.filter (fun x : Fin m → ZMod 3 => auxWt x = t), auxOm (dotProd3 w x) = ∑ x : Fin m → ZMod 3, if t = auxWt x then auxOm (dotProd3 w x) else 0 := by
        rw [Finset.sum_filter]; apply Finset.sum_congr rfl; intro x _
        by_cases hx : auxWt x = t
        · rw [if_pos hx, if_pos hx.symm]
        · rw [if_neg hx, if_neg (fun h => hx h.symm)]
    _ = ∑ j ∈ Finset.range (t + 1), ((auxWt w).choose j : ℂ) * (-1) ^ j * (((m - auxWt w).choose (t - j) : ℂ) * 2 ^ (t - j)) := hcoeff
    _ = (krawtchouk 3 t (auxWt w) m : ℂ) := by
        unfold krawtchouk; push_cast; apply Finset.sum_congr rfl; intro j _; ring
lemma aux_sum_om {m : ℕ} (w : Fin m → ZMod 3) :
    ∑ x : Fin m → ZMod 3, auxOm (dotProd3 w x) = if w = 0 then (3 : ℂ) ^ m else 0 := by
  classical
  have hinner : ∀ j : Fin m, ∑ a : ZMod 3, auxOm (w j * a) = if w j = 0 then 3 else 0 := by
    intro j; rw [aux_sum_zmod3]
    have h2 : w j * 2 = 2 * w j := by ring
    simp only [mul_zero, mul_one, h2, aux_om_zero]
    by_cases hw : w j = 0
    · rw [if_pos hw, hw]
      simp only [mul_zero, aux_om_zero]; ring
    · rw [if_neg hw]
      have h := aux_om_pair (w j)
      rw [if_neg hw] at h; linear_combination h
  calc ∑ x : Fin m → ZMod 3, auxOm (dotProd3 w x) = ∏ j : Fin m, ∑ a : ZMod 3, auxOm (w j * a) := by
        rw [Fintype.prod_sum]; apply Finset.sum_congr rfl; intro x _; rw [aux_om_dot]
    _ = if w = 0 then (3 : ℂ) ^ m else 0 := by
        by_cases hw : w = 0
        · rw [if_pos hw]
          subst hw; simp [hinner, aux_om_zero]
        · rw [if_neg hw]
          obtain ⟨j, hj⟩ : ∃ j, w j ≠ 0 := by
            by_contra h; push_neg at h; exact hw (funext h)
          apply Finset.prod_eq_zero (Finset.mem_univ j); rw [hinner, if_neg hj]
lemma aux_weight_formula {m k : ℕ} (hm : 1 ≤ m) (u : ZMod 3) (v : Fin m → ZMod 3) :
    (subWt (ternaryCodeMap (gFun m k) (u, v)) : ℤ) = if u = 0 then (if v = 0 then 0 else (3 ^ m : ℤ) - 3 ^ (m - 1))
        else if v = 0 then ∑ j ∈ Finset.Icc 1 k, (2 : ℤ) ^ j * (m.choose j : ℤ)
        else (3 ^ m : ℤ) - 3 ^ (m - 1) + lloyd 3 k (auxWt v) m - 1 := by
  classical
  have hA : ∀ a : ZMod 3, a ≠ 0 → ∑ x : Fin m → ZMod 3, auxOm (a * (u * gFun m k x + dotProd3 v x)) = (if v = 0 then (3 : ℂ) ^ m else 0)
          + (auxOm (a * u) - 1) * ((lloyd 3 k (auxWt v) m : ℂ) - 1) := by
    intro a ha; set w : Fin m → ZMod 3 := fun j => a * v j with hw_def
    have hw_wt : auxWt w = auxWt v := by
      unfold auxWt; congr 1; apply Finset.filter_congr; intro j _; simp [hw_def, mul_eq_zero, ha]
    have hw_zero : w = 0 ↔ v = 0 := by
      constructor
      · intro h
        funext j
        have hj := congrFun h j
        simp only [hw_def, Pi.zero_apply, mul_eq_zero, ha, false_or] at hj; exact hj
      · intro h
        funext j; simp [hw_def, h]
    have hdot : ∀ x : Fin m → ZMod 3, a * dotProd3 v x = dotProd3 w x := by
      intro x; unfold dotProd3; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; simp [hw_def, mul_assoc]
    have hterm : ∀ x : Fin m → ZMod 3, auxOm (a * (u * gFun m k x + dotProd3 v x)) = auxOm (dotProd3 w x) + (auxOm (a * u) - 1) * ((if 1 ≤ auxWt x ∧ auxWt x ≤ k then (1 : ℂ) else 0)
                * auxOm (dotProd3 w x)) := by
      intro x
      have hexp : a * (u * gFun m k x + dotProd3 v x) = a * u * gFun m k x + dotProd3 w x := by
        rw [mul_add, hdot]; ring
      have hg : auxOm (a * u * gFun m k x) = 1 + (auxOm (a * u) - 1) * (if 1 ≤ auxWt x ∧ auxWt x ≤ k then (1 : ℂ) else 0) := by
        by_cases hc : 1 ≤ auxWt x ∧ auxWt x ≤ k
        · have hgf : gFun m k x = 1 := by
            unfold gFun; rw [if_pos (show 1 ≤ (Finset.univ.filter (fun i : Fin m => x i ≠ 0)).card ∧ (Finset.univ.filter (fun i : Fin m => x i ≠ 0)).card ≤ k from hc)]
          rw [hgf, if_pos hc]; simp
        · have hgf : gFun m k x = 0 := by
            unfold gFun; rw [if_neg (show ¬ (1 ≤ (Finset.univ.filter (fun i : Fin m => x i ≠ 0)).card ∧ (Finset.univ.filter (fun i : Fin m => x i ≠ 0)).card ≤ k) from hc)]
          rw [hgf, if_neg hc]; simp [aux_om_zero]
      rw [hexp, aux_om_add, hg]; ring
    rw [Finset.sum_congr rfl (fun x _ => hterm x), Finset.sum_add_distrib, ← Finset.mul_sum, aux_sum_om]; congr 1
    · by_cases hv : v = 0
      · rw [if_pos hv, if_pos (hw_zero.mpr hv)]
      · rw [if_neg hv, if_neg (fun h => hv (hw_zero.mp h))]
    · congr 1
      have hgroup : ∑ x : Fin m → ZMod 3, (if 1 ≤ auxWt x ∧ auxWt x ≤ k then (1 : ℂ) else 0) * auxOm (dotProd3 w x) = ∑ t ∈ Finset.Icc 1 k, (krawtchouk 3 t (auxWt v) m : ℂ) := by
        have hfiber := Finset.sum_fiberwise_of_maps_to
          (s := Finset.univ.filter (fun x : Fin m → ZMod 3 => 1 ≤ auxWt x ∧ auxWt x ≤ k))
          (t := Finset.Icc 1 k) (g := auxWt)
          (f := fun x : Fin m → ZMod 3 => auxOm (dotProd3 w x))
          (by
            intro x hx; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx; simp only [Finset.mem_Icc]; exact hx)
        have hleft : ∑ x : Fin m → ZMod 3, (if 1 ≤ auxWt x ∧ auxWt x ≤ k then (1 : ℂ) else 0) * auxOm (dotProd3 w x) = ∑ x ∈ Finset.univ.filter (fun x : Fin m → ZMod 3 =>
                1 ≤ auxWt x ∧ auxWt x ≤ k), auxOm (dotProd3 w x) := by
          rw [Finset.sum_filter]; apply Finset.sum_congr rfl; intro x _
          by_cases hc : 1 ≤ auxWt x ∧ auxWt x ≤ k <;> simp [hc]
        rw [hleft, ← hfiber]; apply Finset.sum_congr rfl; intro t ht; simp only [Finset.mem_Icc] at ht
        have hfilter : (Finset.univ.filter (fun x : Fin m → ZMod 3 => 1 ≤ auxWt x ∧ auxWt x ≤ k)).filter (fun x => auxWt x = t) = Finset.univ.filter (fun x : Fin m → ZMod 3 => auxWt x = t) := by
          ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · intro h; exact h.2
          · intro h
            exact ⟨⟨by omega, by omega⟩, h⟩
        rw [hfilter, aux_coeff_om, hw_wt]
      rw [hgroup, ← aux_lloyd_Icc]
  have hcard : subWt (ternaryCodeMap (gFun m k) (u, v)) = (Finset.univ.filter (fun x : Fin m → ZMod 3 => u * gFun m k x + dotProd3 v x ≠ 0)).card := by
    unfold subWt; apply Finset.card_bij (fun (y : {x : Fin m → ZMod 3 // x ≠ 0}) _ => y.1)
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢; exact hy
    · intro y₁ _ y₂ _ h
      exact Subtype.ext h
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      have hx0 : x ≠ 0 := by
        rintro rfl; apply hx; simp [gFun, dotProd3]
      exact ⟨⟨x, hx0⟩, by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hx, rfl⟩
  have hcount : (subWt (ternaryCodeMap (gFun m k) (u, v)) : ℂ) = (3 : ℂ) ^ m - ((3 : ℂ) ^ m + ∑ x : Fin m → ZMod 3, auxOm (u * gFun m k x + dotProd3 v x)
          + ∑ x : Fin m → ZMod 3, auxOm (2 * (u * gFun m k x + dotProd3 v x))) / 3 := by
    have h1 : (subWt (ternaryCodeMap (gFun m k) (u, v)) : ℂ) = ∑ x : Fin m → ZMod 3, if u * gFun m k x + dotProd3 v x ≠ 0 then (1 : ℂ) else 0 := by
      rw [hcard]
      have h2 : ((Finset.univ.filter (fun x : Fin m → ZMod 3 => u * gFun m k x + dotProd3 v x ≠ 0)).card : ℂ) = ∑ x ∈ Finset.univ.filter (fun x : Fin m → ZMod 3 =>
              u * gFun m k x + dotProd3 v x ≠ 0), (1 : ℂ) := by simp
      rw [h2, Finset.sum_filter]
    rw [h1]
    have hcard3 : ∑ _x : Fin m → ZMod 3, (1 : ℂ) = (3 : ℂ) ^ m := by
      simp [Finset.sum_const, Finset.card_univ]
    calc ∑ x : Fin m → ZMod 3, (if u * gFun m k x + dotProd3 v x ≠ 0 then (1 : ℂ) else 0) = ∑ x : Fin m → ZMod 3, (1 - (1 + auxOm (u * gFun m k x + dotProd3 v x)
              + auxOm (2 * (u * gFun m k x + dotProd3 v x))) / 3) :=
          Finset.sum_congr rfl (fun x _ => aux_ind _)
      _ = (3 : ℂ) ^ m - ((3 : ℂ) ^ m + ∑ x : Fin m → ZMod 3, auxOm (u * gFun m k x + dotProd3 v x) + ∑ x : Fin m → ZMod 3, auxOm (2 * (u * gFun m k x + dotProd3 v x))) / 3 := by
          rw [Finset.sum_sub_distrib, hcard3, ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_add_distrib, hcard3]
  have hS1 := hA 1 (by decide)
  have hS2 := hA 2 (by decide)
  simp only [one_mul] at hS1
  have hpow : (3 : ℂ) ^ m = 3 * (3 : ℂ) ^ (m - 1) := by
    nth_rewrite 1 [show m = (m - 1) + 1 by omega]; rw [pow_succ]; ring
  have hlloyd0 : ((lloyd 3 k 0 m : ℤ) : ℂ) - 1 = ∑ j ∈ Finset.Icc 1 k, (2 : ℂ) ^ j * (m.choose j : ℂ) := by
    rw [aux_lloyd_Icc]; apply Finset.sum_congr rfl; intro j _; rw [aux_kraw_zero]; push_cast; ring
  apply Int.cast_injective (α := ℂ)
  push_cast; rw [hcount, hS1, hS2]
  by_cases hu : u = 0
  · subst hu
    simp only [if_pos rfl, show (2 : ZMod 3) * 0 = 0 from by decide, aux_om_zero]
    by_cases hv : v = 0
    · simp only [if_true, if_pos hv]
      ring
    · simp only [if_neg hv]
      push_cast; rw [hpow]; ring
  · have hpair := aux_om_pair u
    rw [if_neg hu] at hpair
    have hom2 : auxOm (2 * u) = -1 - auxOm u := by linear_combination hpair
    simp only [if_neg hu]
    by_cases hv : v = 0
    · subst hv
      simp only [if_pos rfl]
      have hwt0 : auxWt (0 : Fin m → ZMod 3) = 0 := by simp [auxWt]
      rw [hwt0]
      have hL := hlloyd0
      push_cast; rw [hom2]; linear_combination hL
    · simp only [if_neg hv]
      push_cast; rw [hom2, hpow]; ring
lemma aux_single_wt {m : ℕ} (i : Fin m) {a : ZMod 3} (ha : a ≠ 0) :
    auxWt ((Pi.single i a : Fin m → ZMod 3)) = 1 := by
  unfold auxWt
  have h : Finset.univ.filter (fun j : Fin m => (Pi.single i a : Fin m → ZMod 3) j ≠ 0) = {i} := by
    ext j
    by_cases hj : j = i
    · subst hj; simp [Pi.single_eq_same, ha]
    · simp [Pi.single_eq_of_ne hj, hj]
  rw [h, Finset.card_singleton]
lemma aux_dot_single {m : ℕ} (v : Fin m → ZMod 3) (i : Fin m) (a : ZMod 3) :
    dotProd3 v ((Pi.single i a : Fin m → ZMod 3)) = v i * a := by
  unfold dotProd3; rw [Finset.sum_eq_single i]
  · simp [Pi.single_eq_same]
  · intro j _ hj
    simp [Pi.single_eq_of_ne hj]
  · simp
lemma aux_inj {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) :
    Function.Injective (ternaryCodeMap (gFun m k)) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']; intro p hp
  obtain ⟨u, v⟩ := p
  have heval : ∀ x : Fin m → ZMod 3, x ≠ 0 → u * gFun m k x + dotProd3 v x = 0 := by
    intro x hx
    have h := congrFun hp ⟨x, hx⟩
    simp only [Pi.zero_apply] at h; exact h
  have hg_single : ∀ (i : Fin m) {a : ZMod 3}, a ≠ 0 → gFun m k ((Pi.single i a : Fin m → ZMod 3)) = 1 := by
    intro i a ha; unfold gFun
    have hwt : (Finset.univ.filter (fun j : Fin m => (Pi.single i a : Fin m → ZMod 3) j ≠ 0)).card = 1 := aux_single_wt i ha
    rw [if_pos ⟨by omega, by omega⟩]
  have hsingle : ∀ (i : Fin m) {a : ZMod 3}, a ≠ 0 → u + v i * a = 0 := by
    intro i a ha
    have hx : (Pi.single i a : Fin m → ZMod 3) ≠ 0 := by
      intro h
      have := congrFun h i
      simp [Pi.single_eq_same, ha] at this
    have h := heval ((Pi.single i a : Fin m → ZMod 3)) hx
    rw [hg_single i ha, aux_dot_single] at h; simpa using h
  obtain ⟨i₀⟩ : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have h1 := hsingle i₀ (show (1 : ZMod 3) ≠ 0 by decide)
  have h2 := hsingle i₀ (show (2 : ZMod 3) ≠ 0 by decide)
  have hvi : v i₀ = 0 := by linear_combination h2 - h1
  have hu : u = 0 := by
    rw [hvi] at h1; simpa using h1
  have hv : v = 0 := by
    funext i
    have h := hsingle i (show (1 : ZMod 3) ≠ 0 by decide)
    rw [hu] at h; simpa using h
  simp [hu, hv]
lemma aux_count_wt (i : ℕ) :
    (Finset.univ.filter (fun x : Fin 5 → ZMod 3 => auxWt x = i)).card = 2 ^ i * Nat.choose 5 i := by
  have h := aux_coeff_om (0 : Fin 5 → ZMod 3) i
  rw [show auxWt (0 : Fin 5 → ZMod 3) = 0 by simp [auxWt], aux_kraw_zero] at h
  simp only [dotProd3, Pi.zero_apply, zero_mul, Finset.sum_const_zero, aux_om_zero, Finset.sum_const, nsmul_eq_mul, mul_one] at h; exact_mod_cast h
lemma aux_wt_le {m : ℕ} (x : Fin m → ZMod 3) : auxWt x ≤ m := le_trans (Finset.card_filter_le _ _) (by simp [auxWt])
def auxVal52 (u : ZMod 3) (i : ℕ) : ℕ := if u = 0 then (if i = 0 then 0 else 162)
  else if i = 0 then 50 else if i = 1 then 185 else if i = 2 then 167
  else if i = 3 then 158 else if i = 4 then 158 else 167
lemma aux_wt52 (u : ZMod 3) (v : Fin 5 → ZMod 3) :
    subWt (ternaryCodeMap (gFun 5 2) (u, v)) = auxVal52 u (auxWt v) := by
  unfold auxVal52
  have h := aux_weight_formula (m := 5) (k := 2) (by norm_num) u v
  have hi : auxWt v ≤ 5 := aux_wt_le v
  have hv0 : v = 0 ↔ auxWt v = 0 := by
    constructor
    · intro hv; subst hv; simp [auxWt]
    · intro hv
      by_contra hne
      obtain ⟨j, hj⟩ : ∃ j, v j ≠ 0 := by
        by_contra hc; push_neg at hc; exact hne (funext hc)
      have hpos : 0 < auxWt v := by
        unfold auxWt; rw [Finset.card_pos]; exact ⟨j, by simp [hj]⟩
      omega
  by_cases hu : u = 0 <;> by_cases hv : v = 0 <;>
    simp only [hu, hv, if_true, if_false] at h ⊢
  · simp only [show auxWt (0 : Fin 5 → ZMod 3) = 0 by simp [auxWt], if_true]
    norm_num [Finset.sum_Icc_succ_top, show Nat.choose 5 1 = 5 from by decide, show Nat.choose 5 2 = 10 from by decide] at h; omega
  · have hi0 : auxWt v ≠ 0 := fun hc => hv (hv0.mpr hc)
    simp [hi0]; omega
  · simp only [show auxWt (0 : Fin 5 → ZMod 3) = 0 by simp [auxWt], if_true]
    norm_num [Finset.sum_Icc_succ_top, show Nat.choose 5 1 = 5 from by decide, show Nat.choose 5 2 = 10 from by decide] at h; omega
  · have hi0 : auxWt v ≠ 0 := fun hc => hv (hv0.mpr hc)
    interval_cases hcase : auxWt v <;> simp [hcase] at h ⊢ <;> norm_num [lloyd, krawtchouk, Finset.sum_range_succ, show Nat.choose 5 1 = 5 from by decide, show Nat.choose 5 2 = 10 from by decide,
      show Nat.choose 4 1 = 4 from by decide, show Nat.choose 4 2 = 6 from by decide,
      show Nat.choose 3 1 = 3 from by decide, show Nat.choose 3 2 = 3 from by decide,
      show Nat.choose 2 1 = 2 from by decide, show Nat.choose 2 2 = 1 from by decide,
      show Nat.choose 1 1 = 1 from by decide] at h <;> omega
theorem prove_claim_21 : claim_21 := by
  have hinj := aux_inj (m := 5) (k := 2) (by norm_num) (by norm_num)
  unfold claim_21 weightEnum; trans ∑ p : ZMod 3 × (Fin 5 → ZMod 3), (Polynomial.X : Polynomial ℕ) ^ (subWt (ternaryCodeMap (gFun 5 2) p))
  · set e := LinearEquiv.ofInjective (ternaryCodeMap (gFun 5 2)) hinj with he
    apply Finset.sum_bij (fun c _ => e.symm c)
    · intro c _
      simp
    · intro c₁ _ c₂ _ h
      exact e.symm.injective h
    · intro p _
      exact ⟨e p, @Finset.mem_univ (ternaryCode (gFun 5 2)) (Fintype.ofFinite _) (e p), by simp⟩
    · intro c _
      have hc : ternaryCodeMap (gFun 5 2) (e.symm c) = c.1 := congrArg Subtype.val (LinearEquiv.apply_symm_apply e c)
      rw [hc]
  rw [Fintype.sum_prod_type]
  have hgroup : ∀ u : ZMod 3, (∑ v : Fin 5 → ZMod 3, (Polynomial.X : Polynomial ℕ) ^ (subWt (ternaryCodeMap (gFun 5 2) (u, v))))
        = ∑ i ∈ Finset.range 6, ((2 ^ i * Nat.choose 5 i : ℕ) : Polynomial ℕ) * (Polynomial.X : Polynomial ℕ) ^ (auxVal52 u i) := by
    intro u; rw [← Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (Fin 5 → ZMod 3))) (t := Finset.range 6) (g := auxWt) (f := fun v : Fin 5 → ZMod 3 =>
        (Polynomial.X : Polynomial ℕ) ^ (subWt (ternaryCodeMap (gFun 5 2) (u, v))))
      (by
        intro v _; simp only [Finset.mem_range]
        have := aux_wt_le v
        omega)]
    apply Finset.sum_congr rfl; intro i _
    have hconst : ∀ v ∈ Finset.univ.filter (fun v : Fin 5 → ZMod 3 => auxWt v = i), (Polynomial.X : Polynomial ℕ) ^ (subWt (ternaryCodeMap (gFun 5 2) (u, v)))
          = (Polynomial.X : Polynomial ℕ) ^ (auxVal52 u i) := by
      intro v hv; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv; rw [aux_wt52, hv]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, aux_count_wt, nsmul_eq_mul]
  rw [Finset.sum_congr rfl (fun u _ => hgroup u), aux_sum_zmod3]
  norm_num [auxVal52, Finset.sum_range_succ, show Nat.choose 5 1 = 5 from by decide, show Nat.choose 5 2 = 10 from by decide, show Nat.choose 5 3 = 10 from by decide,
    show Nat.choose 5 4 = 5 from by decide, show Nat.choose 5 5 = 1 from by decide,
    show (1 : ZMod 3) ≠ 0 by decide, show (2 : ZMod 3) ≠ 0 by decide]
  ring

end Sub.S9276
