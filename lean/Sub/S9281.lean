import Mathlib
import Audit.A2498

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9281

open Finset Polynomial Audit.A2498
noncomputable def aux548Om (q : ℕ) (s : ZMod q) : ℂ := zeta q ^ s.val
def aux548Wt {q m : ℕ} (x : Fin m → ZMod q) : ℕ := (Finset.univ.filter (fun j : Fin m => x j ≠ 0)).card
lemma aux548_zeta_prim {q : ℕ} (hq : q ≠ 0) : IsPrimitiveRoot (zeta q) q := by
  have h := Complex.isPrimitiveRoot_exp q hq
  have hz : zeta q = Complex.exp (2 * Real.pi * Complex.I / (q : ℕ)) := by
    unfold zeta; norm_num
  rw [hz]; exact h
lemma aux548_om_zero (q : ℕ) : aux548Om q 0 = 1 := by
  unfold aux548Om; simp
lemma aux548_om_add {q : ℕ} [NeZero q] (s t : ZMod q) :
    aux548Om q (s + t) = aux548Om q s * aux548Om q t := by
  have hord : orderOf (zeta q) = q :=
    (aux548_zeta_prim (NeZero.ne q)).eq_orderOf.symm
  unfold aux548Om
  have hmod : (s.val + t.val) % q = (s.val + t.val) % orderOf (zeta q) := by rw [hord]
  rw [ZMod.val_add, hmod, pow_mod_orderOf, pow_add]
lemma aux548_om_mul {q : ℕ} [NeZero q] (s t : ZMod q) :
    aux548Om q (s * t) = (zeta q ^ s.val) ^ t.val := by
  have hord : orderOf (zeta q) = q :=
    (aux548_zeta_prim (NeZero.ne q)).eq_orderOf.symm
  unfold aux548Om
  have hmod : (s.val * t.val) % q = (s.val * t.val) % orderOf (zeta q) := by rw [hord]
  rw [ZMod.val_mul, hmod, pow_mod_orderOf, pow_mul]
lemma aux548_sum_char {q : ℕ} [NeZero q] (s : ZMod q) :
    ∑ a : ZMod q, aux548Om q (s * a) = if s = 0 then (q : ℂ) else 0 := by
  by_cases hs : s = 0
  · rw [if_pos hs, hs]
    simp [aux548_om_zero]
  · rw [if_neg hs]
    have hterm : ∀ a : ZMod q, aux548Om q (s * a) = (zeta q ^ s.val) ^ a.val :=
      fun a => aux548_om_mul s a
    rw [Finset.sum_congr rfl (fun a _ => hterm a)]
    have hbij : ∑ a : ZMod q, (zeta q ^ s.val) ^ a.val
        = ∑ r ∈ Finset.range q, (zeta q ^ s.val) ^ r := by
      apply Finset.sum_bij (fun a _ => a.val)
      · intro a _
        exact Finset.mem_range.mpr (ZMod.val_lt a)
      · intro a _ b _ hab
        exact ZMod.val_injective q hab
      · intro r hr
        exact ⟨(r : ZMod q), Finset.mem_univ _, ZMod.val_natCast_of_lt (Finset.mem_range.mp hr)⟩
      · intro a _
        rfl
    rw [hbij]
    have hx1 : zeta q ^ s.val ≠ 1 := by
      intro h
      have hdvd : q ∣ s.val := (aux548_zeta_prim (NeZero.ne q)).pow_eq_one_iff_dvd s.val |>.mp h
      have hlt : s.val < q := ZMod.val_lt s
      have hpos : 0 < s.val := ZMod.val_pos.mpr hs
      exact absurd (Nat.le_of_dvd hpos hdvd) (not_le.mpr hlt)
    have hpow : (zeta q ^ s.val) ^ q = 1 := by
      rw [← pow_mul, mul_comm s.val q, pow_mul,
        (aux548_zeta_prim (NeZero.ne q)).pow_eq_one, one_pow]
    have hgeom := geom_sum_mul (zeta q ^ s.val) q
    rw [hpow] at hgeom
    simp only [sub_self] at hgeom
    have hne : zeta q ^ s.val - 1 ≠ 0 := sub_ne_zero.mpr hx1
    exact (mul_eq_zero.mp hgeom).resolve_right hne
lemma aux548_sum_ne {q : ℕ} [NeZero q] (s : ZMod q) :
    ∑ a ∈ Finset.univ.filter (fun a : ZMod q => a ≠ 0), aux548Om q (s * a)
      = if s = 0 then (q : ℂ) - 1 else -1 := by
  have hsplit := Finset.add_sum_erase Finset.univ (fun a : ZMod q => aux548Om q (s * a))
    (Finset.mem_univ 0)
  have hfilter : Finset.univ.filter (fun a : ZMod q => a ≠ 0) = Finset.univ.erase 0 := by
    ext a; simp [eq_comm]
  rw [hfilter]
  have h0 : aux548Om q (s * 0) = 1 := by simp [aux548_om_zero]
  rw [h0, aux548_sum_char] at hsplit
  by_cases hs : s = 0
  · rw [if_pos hs] at hsplit ⊢
    linear_combination hsplit
  · rw [if_neg hs] at hsplit ⊢
    linear_combination hsplit
lemma aux548_om_sum_finset {q : ℕ} [NeZero q] {ι : Type} [DecidableEq ι]
    (s : Finset ι) (f : ι → ZMod q) :
    aux548Om q (∑ j ∈ s, f j) = ∏ j ∈ s, aux548Om q (f j) := by
  induction s using Finset.induction with
  | empty => simp [aux548_om_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, aux548_om_add, ih]
lemma aux548_coeff_one_add (c : ℂ) (n k : ℕ) :
    ((1 + Polynomial.C c * Polynomial.X) ^ n).coeff k = (n.choose k : ℂ) * c ^ k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp
    | succ k => simp [Polynomial.coeff_one]
  | succ n ih =>
    have hmul : (1 + Polynomial.C c * Polynomial.X) ^ (n + 1) = (1 + Polynomial.C c * Polynomial.X) ^ n
          + Polynomial.C c * Polynomial.X * (1 + Polynomial.C c * Polynomial.X) ^ n := by
      rw [pow_succ]; ring
    rw [hmul, Polynomial.coeff_add, ih]; cases k with
    | zero => simp
    | succ k =>
      have h1 : (Polynomial.C c * Polynomial.X * (1 + Polynomial.C c * Polynomial.X) ^ n).coeff (k + 1) = c * ((1 + Polynomial.C c * Polynomial.X) ^ n).coeff k := by
        rw [mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul]
      rw [h1, ih, Nat.choose_succ_succ]; push_cast; ring
lemma aux548_coeff_om {q m : ℕ} [NeZero q] (u : Fin m → ZMod q) (t : ℕ) :
    ∑ v ∈ Finset.univ.filter (fun v : Fin m → ZMod q => aux548Wt v = t),
        aux548Om q (∑ j : Fin m, u j * v j)
      = (krawtchouk q t (aux548Wt u) m : ℂ) := by
  classical
  have hfactor : ∀ j : Fin m,
      (1 + Polynomial.C (if u j = 0 then (q : ℂ) - 1 else -1) * Polynomial.X)
        = ∑ a : ZMod q, Polynomial.C (aux548Om q (u j * a))
            * Polynomial.X ^ (if a ≠ 0 then 1 else 0) := by
    intro j
    have hsplit := Finset.add_sum_erase Finset.univ
      (fun a : ZMod q => Polynomial.C (aux548Om q (u j * a))
        * Polynomial.X ^ (if a ≠ 0 then 1 else 0)) (Finset.mem_univ 0)
    have h0 : Polynomial.C (aux548Om q (u j * 0))
        * Polynomial.X ^ (if (0 : ZMod q) ≠ 0 then 1 else 0) = 1 := by
      simp [aux548_om_zero]
    rw [h0] at hsplit
    have hrest : ∑ a ∈ Finset.univ.erase 0, Polynomial.C (aux548Om q (u j * a))
          * Polynomial.X ^ (if a ≠ 0 then 1 else 0)
        = Polynomial.C (∑ a ∈ Finset.univ.filter (fun a : ZMod q => a ≠ 0),
            aux548Om q (u j * a)) * Polynomial.X := by
      have hfilter : Finset.univ.filter (fun a : ZMod q => a ≠ 0) = Finset.univ.erase 0 := by
        ext a; simp [eq_comm]
      rw [hfilter, map_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro a ha
      have ha0 : a ≠ 0 := by
        have := Finset.mem_erase.mp ha
        exact this.1
      rw [if_pos ha0, pow_one]
    rw [hrest, aux548_sum_ne] at hsplit
    rw [← hsplit]
  have hpoly : (∑ v : Fin m → ZMod q, Polynomial.C (aux548Om q (∑ j : Fin m, u j * v j))
        * Polynomial.X ^ (aux548Wt v))
      = (1 + Polynomial.C (-1) * Polynomial.X) ^ (aux548Wt u)
        * (1 + Polynomial.C ((q : ℂ) - 1) * Polynomial.X) ^ (m - aux548Wt u) := by
    calc (∑ v : Fin m → ZMod q, Polynomial.C (aux548Om q (∑ j : Fin m, u j * v j))
          * Polynomial.X ^ (aux548Wt v))
        = ∏ j : Fin m, ∑ a : ZMod q, Polynomial.C (aux548Om q (u j * a))
            * Polynomial.X ^ (if a ≠ 0 then 1 else 0) := by
          rw [Fintype.prod_sum]; apply Finset.sum_congr rfl; intro v _
          rw [Finset.prod_mul_distrib, ← map_prod, Finset.prod_pow_eq_pow_sum,
            ← aux548_om_sum_finset]; congr 2
          unfold aux548Wt; rw [Finset.card_filter]
      _ = ∏ j : Fin m, (1 + Polynomial.C (if u j = 0 then (q : ℂ) - 1 else -1)
            * Polynomial.X) :=
          Finset.prod_congr rfl (fun j _ => (hfactor j).symm)
      _ = (∏ j ∈ Finset.univ.filter (fun j : Fin m => u j ≠ 0),
            (1 + Polynomial.C (-1) * Polynomial.X))
          * ∏ j ∈ Finset.univ.filter (fun j : Fin m => ¬ u j ≠ 0),
            (1 + Polynomial.C ((q : ℂ) - 1) * Polynomial.X) := by
          rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j : Fin m => u j ≠ 0)
            (fun j => 1 + Polynomial.C (if u j = 0 then (q : ℂ) - 1 else -1) * Polynomial.X)]
          congr 1
          · apply Finset.prod_congr rfl
            intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
            rw [if_neg hj]
          · apply Finset.prod_congr rfl
            intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hj
            rw [if_pos hj]
      _ = (1 + Polynomial.C (-1) * Polynomial.X) ^ (aux548Wt u)
          * (1 + Polynomial.C ((q : ℂ) - 1) * Polynomial.X) ^ (m - aux548Wt u) := by
          have hcard : (Finset.univ.filter (fun j : Fin m => ¬ u j ≠ 0)).card
              = m - aux548Wt u := by
            have h := Finset.card_filter_add_card_filter_not
              (s := (Finset.univ : Finset (Fin m))) (fun j : Fin m => u j ≠ 0)
            simp only [Finset.card_univ, Fintype.card_fin] at h; unfold aux548Wt; omega
          rw [Finset.prod_const, Finset.prod_const, hcard]; rfl
  have hcoeff := congrArg (fun p : ℂ[X] => p.coeff t) hpoly
  rw [Polynomial.finsetSum_coeff] at hcoeff
  simp only [Polynomial.coeff_C_mul_X_pow] at hcoeff
  rw [Polynomial.coeff_mul] at hcoeff
  have hanti : (∑ ij ∈ Finset.HasAntidiagonal.antidiagonal t,
        ((1 + Polynomial.C (-1 : ℂ) * Polynomial.X) ^ (aux548Wt u)).coeff ij.1
          * ((1 + Polynomial.C ((q : ℂ) - 1) * Polynomial.X) ^ (m - aux548Wt u)).coeff ij.2)
      = ∑ j ∈ Finset.range (t + 1),
          ((1 + Polynomial.C (-1 : ℂ) * Polynomial.X) ^ (aux548Wt u)).coeff j
            * ((1 + Polynomial.C ((q : ℂ) - 1) * Polynomial.X) ^ (m - aux548Wt u)).coeff (t - j) :=
    Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b => ((1 + Polynomial.C (-1 : ℂ) * Polynomial.X) ^ (aux548Wt u)).coeff a
        * ((1 + Polynomial.C ((q : ℂ) - 1) * Polynomial.X) ^ (m - aux548Wt u)).coeff b) t
  rw [hanti] at hcoeff; simp only [aux548_coeff_one_add] at hcoeff
  calc ∑ v ∈ Finset.univ.filter (fun v : Fin m → ZMod q => aux548Wt v = t),
        aux548Om q (∑ j : Fin m, u j * v j)
      = ∑ v : Fin m → ZMod q, if t = aux548Wt v then aux548Om q (∑ j : Fin m, u j * v j) else 0 := by
        rw [Finset.sum_filter]; apply Finset.sum_congr rfl; intro v _
        by_cases hv : aux548Wt v = t
        · rw [if_pos hv, if_pos hv.symm]
        · rw [if_neg hv, if_neg (fun h => hv h.symm)]
    _ = ∑ j ∈ Finset.range (t + 1), ((aux548Wt u).choose j : ℂ) * (-1) ^ j
          * (((m - aux548Wt u).choose (t - j) : ℂ) * ((q : ℂ) - 1) ^ (t - j)) := hcoeff
    _ = (krawtchouk q t (aux548Wt u) m : ℂ) := by
        unfold krawtchouk; push_cast; apply Finset.sum_congr rfl; intro j _; ring
theorem prove_claim_7 : claim_7 := by
  intro q m t hq hm ht
  haveI : NeZero q := ⟨by omega⟩
  intro u
  have h := aux548_coeff_om u t
  unfold aux548Om aux548Wt at h
  exact h

end Sub.S9281
