import Mathlib
import Audit.A2498

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9277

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
lemma aux_kraw_coeff (i m t : ℕ) :
    ((1 + Polynomial.C (-1 : ℂ) * Polynomial.X) ^ i * (1 + Polynomial.C (2 : ℂ) * Polynomial.X) ^ (m - i)).coeff t = (krawtchouk 3 t i m : ℂ) := by
  rw [Polynomial.coeff_mul]
  have hanti : (∑ ij ∈ Finset.HasAntidiagonal.antidiagonal t, ((1 + Polynomial.C (-1 : ℂ) * Polynomial.X) ^ i).coeff ij.1 * ((1 + Polynomial.C (2 : ℂ) * Polynomial.X) ^ (m - i)).coeff ij.2)
      = ∑ j ∈ Finset.range (t + 1), ((1 + Polynomial.C (-1 : ℂ) * Polynomial.X) ^ i).coeff j * ((1 + Polynomial.C (2 : ℂ) * Polynomial.X) ^ (m - i)).coeff (t - j) :=
    Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b => ((1 + Polynomial.C (-1 : ℂ) * Polynomial.X) ^ i).coeff a * ((1 + Polynomial.C (2 : ℂ) * Polynomial.X) ^ (m - i)).coeff b) t
  rw [hanti]; simp only [aux_coeff_one_add]; unfold krawtchouk; push_cast; apply Finset.sum_congr rfl; intro j _; ring
lemma aux_lloyd_eq {k i m : ℕ} (hi : 1 ≤ i) (him : i ≤ m) :
    lloyd 3 k i m = krawtchouk 3 k (i - 1) (m - 1) := by
  apply Int.cast_injective (α := ℂ)
  have hQ : ∀ t : ℕ, ((1 + Polynomial.C (-1 : ℂ) * Polynomial.X) ^ (i - 1) * (1 + Polynomial.C (2 : ℂ) * Polynomial.X) ^ (m - i)).coeff t = (krawtchouk 3 t (i - 1) (m - 1) : ℂ) := by
    intro t
    have h := aux_kraw_coeff (i - 1) (m - 1) t
    rwa [show m - 1 - (i - 1) = m - i by omega] at h
  have hP : ∀ t : ℕ, ((1 + Polynomial.C (-1 : ℂ) * Polynomial.X) ^ i * (1 + Polynomial.C (2 : ℂ) * Polynomial.X) ^ (m - i)).coeff t = ((1 + Polynomial.C (-1 : ℂ) * Polynomial.X) ^ (i - 1)
            * (1 + Polynomial.C (2 : ℂ) * Polynomial.X) ^ (m - i)).coeff t
          - if t = 0 then 0
            else ((1 + Polynomial.C (-1 : ℂ) * Polynomial.X) ^ (i - 1) * (1 + Polynomial.C (2 : ℂ) * Polynomial.X) ^ (m - i)).coeff (t - 1) := by
    intro t
    have hfac : (1 + Polynomial.C (-1 : ℂ) * Polynomial.X) ^ i = (1 - Polynomial.X) * (1 + Polynomial.C (-1 : ℂ) * Polynomial.X) ^ (i - 1) := by
      have hbase : (1 + Polynomial.C (-1 : ℂ) * Polynomial.X) = (1 - Polynomial.X) := by
        rw [map_neg, Polynomial.C_1]; ring
      rw [hbase, show i = (i - 1) + 1 by omega, pow_succ]; exact mul_comm _ _
    have hexp : (1 - Polynomial.X) * ((1 + Polynomial.C (-1 : ℂ) * Polynomial.X) ^ (i - 1) * (1 + Polynomial.C (2 : ℂ) * Polynomial.X) ^ (m - i))
        = ((1 + Polynomial.C (-1 : ℂ) * Polynomial.X) ^ (i - 1) * (1 + Polynomial.C (2 : ℂ) * Polynomial.X) ^ (m - i)) - Polynomial.X * ((1 + Polynomial.C (-1 : ℂ) * Polynomial.X) ^ (i - 1)
            * (1 + Polynomial.C (2 : ℂ) * Polynomial.X) ^ (m - i)) := by ring
    rw [hfac, mul_assoc, hexp, Polynomial.coeff_sub]; cases t with
    | zero => simp
    | succ t => simp [Polynomial.coeff_X_mul]
  have hsum : ((lloyd 3 k i m : ℤ) : ℂ) = ∑ t ∈ Finset.range (k + 1), ((1 + Polynomial.C (-1 : ℂ) * Polynomial.X) ^ i * (1 + Polynomial.C (2 : ℂ) * Polynomial.X) ^ (m - i)).coeff t := by
    unfold lloyd; push_cast; apply Finset.sum_congr rfl; intro t _; rw [aux_kraw_coeff]
  have htele : ∀ k : ℕ, ∑ t ∈ Finset.range (k + 1), ((1 + Polynomial.C (-1 : ℂ) * Polynomial.X) ^ i * (1 + Polynomial.C (2 : ℂ) * Polynomial.X) ^ (m - i)).coeff t
        = (krawtchouk 3 k (i - 1) (m - 1) : ℂ) := by
    intro k
    induction k with
    | zero =>
      rw [Finset.sum_range_one, hP 0]; simp only [if_true, sub_zero, hQ 0, aux_kraw_zero_t, Int.cast_one]
    | succ k ih =>
      rw [Finset.sum_range_succ, ih, hP (k + 1)]; simp only [show ¬ (k + 1 = 0) by omega, if_false, Nat.add_sub_cancel]; rw [← hQ k, ← hQ (k + 1)]; ring
  rw [hsum]; exact htele k
lemma aux_lloyd_bound {k i m : ℕ} (hi : 1 ≤ i) (him : i ≤ m) :
    |lloyd 3 k i m| ≤ ((2 ^ k * (m - 1).choose k : ℕ) : ℤ) := by
  rw [aux_lloyd_eq hi him]; unfold krawtchouk; rw [show m - 1 - (i - 1) = m - i by omega]
  calc |∑ j ∈ Finset.range (k + 1), (-1 : ℤ) ^ j * ((3 : ℤ) - 1) ^ (k - j) * ((i - 1).choose j : ℤ) * ((m - i).choose (k - j) : ℤ)|
      ≤ ∑ j ∈ Finset.range (k + 1), |(-1 : ℤ) ^ j * ((3 : ℤ) - 1) ^ (k - j) * ((i - 1).choose j : ℤ) * ((m - i).choose (k - j) : ℤ)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ Finset.range (k + 1), (2 : ℤ) ^ k * ((i - 1).choose j : ℤ) * ((m - i).choose (k - j) : ℤ) := by
        apply Finset.sum_le_sum; intro j hj; simp only [Finset.mem_range] at hj
        have h2 : (2 : ℤ) ^ (k - j) ≤ (2 : ℤ) ^ k := pow_le_pow_right₀ (by norm_num) (by omega)
        simp only [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, Nat.abs_cast, show ((3 : ℤ) - 1) = 2 from rfl, abs_of_nonneg (show (0 : ℤ) ≤ 2 by norm_num)]; gcongr
    _ = ((2 ^ k * (m - 1).choose k : ℕ) : ℤ) := by
        have hv := Nat.add_choose_eq (i - 1) (m - i) k
        rw [show i - 1 + (m - i) = m - 1 by omega] at hv
        have hanti : (∑ ij ∈ Finset.HasAntidiagonal.antidiagonal k, (i - 1).choose ij.1 * (m - i).choose ij.2) = ∑ j ∈ Finset.range (k + 1), (i - 1).choose j * (m - i).choose (k - j) :=
          Nat.sum_antidiagonal_eq_sum_range_succ
            (fun a b => (i - 1).choose a * (m - i).choose b) k
        rw [hanti] at hv
        have hvZ : ((m - 1).choose k : ℤ) = ∑ j ∈ Finset.range (k + 1), ((i - 1).choose j : ℤ) * ((m - i).choose (k - j) : ℤ) := by
          exact_mod_cast hv
        have hfactor : (∑ j ∈ Finset.range (k + 1), (2 : ℤ) ^ k * ((i - 1).choose j : ℤ) * ((m - i).choose (k - j) : ℤ)) = (2 : ℤ) ^ k * ∑ j ∈ Finset.range (k + 1),
                ((i - 1).choose j : ℤ) * ((m - i).choose (k - j) : ℤ) := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
        rw [hfactor]; push_cast; rw [hvZ]
lemma aux_sum_a (n : ℕ) : ∑ j ∈ Finset.range (n + 1), 2 ^ j * n.choose j = 3 ^ n := by
  rw [show (3 : ℕ) ^ n = (2 + 1) ^ n by norm_num, add_pow]; apply Finset.sum_congr rfl; intro j _; simp [mul_comm]
lemma aux_term_le {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    2 ^ k * n.choose k + 1 ≤ 3 ^ n := by
  have h := Finset.sum_le_sum_of_subset_of_nonneg
    (s := ({0, k} : Finset ℕ)) (t := Finset.range (n + 1))
    (f := fun j => 2 ^ j * n.choose j)
    (by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx; simp only [Finset.mem_range]; omega)
    (by
      intro x _ _; positivity)
  rw [aux_sum_a, Finset.sum_pair (by omega : (0 : ℕ) ≠ k)] at h; simp only [pow_zero, Nat.choose_zero_right, one_mul] at h; omega
lemma aux_wmin_le {m k : ℕ} (hk : 1 ≤ k) (h2k : 2 * k ≤ m - 1) :
    ∑ j ∈ Finset.Icc 1 k, 2 ^ j * m.choose j ≤ 3 ^ (m - 1) := by
  have hm : 1 ≤ m := by omega
  have hpair : ∀ j ∈ Finset.Icc 1 k, 2 * (2 ^ j * m.choose j) ≤ 2 ^ (m - j) * m.choose (m - j) := by
    intro j hj; simp only [Finset.mem_Icc] at hj; rw [Nat.choose_symm (by omega : j ≤ m)]
    have hpow : 2 ^ (j + 1) ≤ 2 ^ (m - j) := pow_le_pow_right₀ (by norm_num) (by omega)
    calc 2 * (2 ^ j * m.choose j) = 2 ^ (j + 1) * m.choose j := by ring
      _ ≤ 2 ^ (m - j) * m.choose j := Nat.mul_le_mul_right _ hpow
  have hreindex : ∑ j ∈ Finset.Icc 1 k, 2 ^ (m - j) * m.choose (m - j) = ∑ j ∈ Finset.Icc (m - k) (m - 1), 2 ^ j * m.choose j := by
    apply Finset.sum_bij (fun j _ => m - j)
    · intro j hj
      simp only [Finset.mem_Icc] at hj ⊢; omega
    · intro a ha b hb h
      simp only [Finset.mem_Icc] at ha hb; omega
    · intro y hy
      simp only [Finset.mem_Icc] at hy; exact ⟨m - y, by simp only [Finset.mem_Icc]; omega, by omega⟩
    · intro j _
      rfl
  have hdisj : Disjoint (Finset.Icc 1 k) (Finset.Icc (m - k) (m - 1)) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2; simp only [Finset.mem_Icc] at hx1 hx2; omega
  have hle : (∑ j ∈ Finset.Icc 1 k, 2 ^ j * m.choose j) + ∑ j ∈ Finset.Icc (m - k) (m - 1), 2 ^ j * m.choose j ≤ 3 ^ m := by
    rw [← Finset.sum_union hdisj]; exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg (by
        intro x hx; simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_range] at hx ⊢; omega)
      (by
        intro x _ _; positivity)) (le_of_eq (aux_sum_a m))
  have h2w : 2 * ∑ j ∈ Finset.Icc 1 k, 2 ^ j * m.choose j ≤ ∑ j ∈ Finset.Icc (m - k) (m - 1), 2 ^ j * m.choose j := by
    rw [Finset.mul_sum, ← hreindex]; exact Finset.sum_le_sum hpair
  have h3m : 3 ^ m = 3 * 3 ^ (m - 1) := by
    nth_rewrite 1 [show m = (m - 1) + 1 by omega]; rw [pow_succ]; ring
  omega
lemma aux_wt_le {m : ℕ} (x : Fin m → ZMod 3) : auxWt x ≤ m := le_trans (Finset.card_filter_le _ _) (by simp [auxWt])
lemma aux_wt_pos {m : ℕ} {v : Fin m → ZMod 3} (hv : v ≠ 0) : 1 ≤ auxWt v := by
  obtain ⟨j, hj⟩ : ∃ j, v j ≠ 0 := by
    by_contra hc; push_neg at hc; exact hv (funext hc)
  unfold auxWt
  have hmem : j ∈ Finset.univ.filter (fun j : Fin m => v j ≠ 0) := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩
  have hpos := Finset.card_pos.mpr ⟨j, hmem⟩
  omega
theorem prove_claim_17 : claim_17 := by
  intro m k hm hk hkm
  have h2k : 2 * k ≤ m - 1 := by omega
  have hm1 : 1 ≤ m := by omega
  set wmin : ℕ := ∑ j ∈ Finset.Icc 1 k, 2 ^ j * m.choose j with hwmin_def
  set wmax : ℕ := 3 ^ m - 3 ^ (m - 1) + 2 ^ k * (m - 1).choose k - 1 with hwmax_def
  have h3m : 3 ^ m = 3 * 3 ^ (m - 1) := by
    nth_rewrite 1 [show m = (m - 1) + 1 by omega]; rw [pow_succ]; ring
  have hterm_pos : 1 ≤ 2 ^ k * (m - 1).choose k := Nat.mul_pos (pow_pos (by norm_num) k) (Nat.choose_pos (by omega))
  have hwmin_le : wmin ≤ 3 ^ (m - 1) := aux_wmin_le (by omega) h2k
  have hterm_le : 2 ^ k * (m - 1).choose k + 1 ≤ 3 ^ (m - 1) := aux_term_le (by omega) (by omega)
  have hwmax_eq : (wmax : ℤ) = 2 * (3 : ℤ) ^ (m - 1) + ((2 ^ k * (m - 1).choose k : ℕ) : ℤ) - 1 := by
    rw [hwmax_def]; zify [show 3 ^ (m - 1) ≤ 3 ^ m by omega, show 1 ≤ 3 ^ m - 3 ^ (m - 1) + 2 ^ k * (m - 1).choose k by omega]
    have h3mZ : (3 : ℤ) ^ m = 3 * (3 : ℤ) ^ (m - 1) := by exact_mod_cast h3m
    omega
  have hwminZ : (wmin : ℤ) ≤ (3 : ℤ) ^ (m - 1) := by exact_mod_cast hwmin_le
  have hterm_leZ : ((2 ^ k * (m - 1).choose k : ℕ) : ℤ) + 1 ≤ (3 : ℤ) ^ (m - 1) := by
    exact_mod_cast hterm_le
  have h3mZ : (3 : ℤ) ^ m = 3 * (3 : ℤ) ^ (m - 1) := by exact_mod_cast h3m
  have hTpos : (1 : ℤ) ≤ (3 : ℤ) ^ (m - 1) := one_le_pow₀ (by norm_num)
  have hterm_posZ : (1 : ℤ) ≤ ((2 ^ k * (m - 1).choose k : ℕ) : ℤ) := by
    exact_mod_cast hterm_pos
  have hterm_cast : ((2 ^ k * (m - 1).choose k : ℕ) : ℤ) = ((2 ^ k : ℕ) : ℤ) * ((m - 1).choose k : ℤ) := by push_cast; ring
  rw [hterm_cast] at hwmax_eq hterm_leZ hterm_posZ
  have hbound : ∀ u : ZMod 3, ∀ v : Fin m → ZMod 3, ¬ (u = 0 ∧ v = 0) → wmin ≤ subWt (ternaryCodeMap (gFun m k) (u, v)) ∧ subWt (ternaryCodeMap (gFun m k) (u, v)) ≤ wmax := by
    intro u v hne
    have hW := aux_weight_formula (m := m) (k := k) hm1 u v
    by_cases hu : u = 0
    · have hv : v ≠ 0 := fun hv => hne ⟨hu, hv⟩
      simp only [if_pos hu, if_neg hv] at hW
      constructor <;> omega
    · by_cases hv : v = 0
      · simp only [if_neg hu, if_pos hv] at hW
        have hsumZ : (∑ j ∈ Finset.Icc 1 k, (2 : ℤ) ^ j * (m.choose j : ℤ)) = (wmin : ℤ) := by
          rw [hwmin_def]; push_cast; apply Finset.sum_congr rfl; intro j _; ring
        constructor <;> omega
      · simp only [if_neg hu, if_neg hv] at hW
        have hlloyd := aux_lloyd_bound (k := k) (i := auxWt v) (m := m)
          (aux_wt_pos hv) (aux_wt_le v)
        obtain ⟨hlloyd1, hlloyd2⟩ := abs_le.mp hlloyd
        rw [hterm_cast] at hlloyd1 hlloyd2
        constructor <;> omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro c hc hc0
    obtain ⟨⟨u, v⟩, rfl⟩ := hc
    apply hbound; rintro ⟨rfl, rfl⟩; apply hc0; funext x; simp [ternaryCodeMap, dotProd3]
  · refine ⟨ternaryCodeMap (gFun m k) (1, 0), ⟨(1, 0), rfl⟩, ?_⟩
    have hW := aux_weight_formula (m := m) (k := k) hm1 1 0
    simp only [show (1 : ZMod 3) ≠ 0 by decide, if_true, if_false] at hW
    have hsumZ : (∑ j ∈ Finset.Icc 1 k, (2 : ℤ) ^ j * (m.choose j : ℤ)) = (wmin : ℤ) := by
      rw [hwmin_def]; push_cast; apply Finset.sum_congr rfl; intro j _; ring
    omega
  · obtain ⟨i₀⟩ : Nonempty (Fin m) := ⟨⟨0, hm1⟩⟩
    refine ⟨ternaryCodeMap (gFun m k) (1, Pi.single i₀ 1), ⟨(1, Pi.single i₀ 1), rfl⟩, ?_⟩
    have hv : (Pi.single i₀ 1 : Fin m → ZMod 3) ≠ 0 := by
      intro h
      have h1 := congrFun h i₀
      simp at h1
    have hW := aux_weight_formula (m := m) (k := k) hm1 1 (Pi.single i₀ 1)
    simp only [show (1 : ZMod 3) ≠ 0 by decide, hv, if_true, if_false, aux_single_wt i₀ (show (1 : ZMod 3) ≠ 0 by decide)] at hW
    have hlloyd : lloyd 3 k 1 m = ((2 ^ k * (m - 1).choose k : ℕ) : ℤ) := by
      rw [aux_lloyd_eq (by norm_num) (by omega)]; simp only [Nat.sub_self, aux_kraw_zero]; push_cast; ring
    rw [hterm_cast] at hlloyd; omega
  · have h2pow : 2 ^ (k + 1) = 2 * 2 ^ k := by
      rw [pow_succ]; ring
    omega

end Sub.S9277
