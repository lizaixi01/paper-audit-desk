import Mathlib
import Audit.A8665

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9314

open Polynomial PowerSeries Finset
open Audit.A8665

theorem w70_poly_prod_roots (d : ℕ) (hd : 0 < d) (a α : ℂ)
    (hα : α ^ d = a) (hα0 : α ≠ 0) :
    Polynomial.X ^ d - Polynomial.C a =
      ∏ ζ ∈ Polynomial.nthRootsFinset d a, (Polynomial.X - Polynomial.C ζ) := by
  have hprim : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / d)) d :=
    Complex.isPrimitiveRoot_exp d (Nat.pos_iff_ne_zero.mp hd)
  set ζ0 := Complex.exp (2 * Real.pi * Complex.I / d) with hζ0
  have ha0 : a ≠ 0 := by rw [← hα]; exact pow_ne_zero d hα0
  have hset : Polynomial.nthRootsFinset d a =
      (Finset.range d).image (fun i => ζ0 ^ i * α) := by
    ext x
    simp only [Polynomial.mem_nthRootsFinset hd, Finset.mem_image, Finset.mem_range]
    constructor
    · intro hx
      have hy : (x * α⁻¹) ^ d = 1 := by
        rw [mul_pow, hx, inv_pow, hα]; exact mul_inv_cancel₀ ha0
      haveI : NeZero d := ⟨Nat.pos_iff_ne_zero.mp hd⟩
      obtain ⟨i, hi, hii⟩ := hprim.eq_pow_of_pow_eq_one hy
      exact ⟨i, hi, by rw [hii, mul_assoc, inv_mul_cancel₀ hα0, mul_one]⟩
    · rintro ⟨i, hi, rfl⟩
      rw [mul_pow, ← pow_mul, mul_comm i d, pow_mul, hprim.pow_eq_one, one_pow, hα, one_mul]
  have hinj : ∀ i ∈ Finset.range d, ∀ j ∈ Finset.range d,
      ζ0 ^ i * α = ζ0 ^ j * α → i = j := by
    intro i hi j hj h
    have h2 : ζ0 ^ i = ζ0 ^ j := mul_right_cancel₀ hα0 h
    exact hprim.pow_inj (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) h2
  have hprod := X_pow_sub_C_eq_prod hprim hd hα
  rw [hset, Finset.prod_image hinj]
  exact hprod

theorem w70_ps_prod_roots (d : ℕ) (hd : 0 < d) (a α : ℂ)
    (hα : α ^ d = a) (hα0 : α ≠ 0) :
    ∏ ζ ∈ Polynomial.nthRootsFinset d a,
        (PowerSeries.X - PowerSeries.C ζ)
      = PowerSeries.X ^ d - PowerSeries.C a := by
  have h := w70_poly_prod_roots d hd a α hα hα0
  have h2 := congrArg (Polynomial.aeval (PowerSeries.X : PowerSeries ℂ)) h
  simp only [map_sub, map_pow, map_prod, Polynomial.aeval_X, Polynomial.aeval_C,
     ] at h2
  exact h2.symm

theorem w70_prod_roots_one_sub (d : ℕ) (hd : 0 < d) (a α : ℂ)
    (hα : α ^ d = a) (hα0 : α ≠ 0) :
    ∏ ζ ∈ Polynomial.nthRootsFinset d a, (1 - PowerSeries.C ζ * PowerSeries.X)
      = 1 - PowerSeries.C a * PowerSeries.X ^ d := by
  have ha0 : a ≠ 0 := by rw [← hα]; exact pow_ne_zero d hα0
  have hroots_ne : ∀ ζ ∈ Polynomial.nthRootsFinset d a, ζ ≠ 0 := by
    intro ζ hζ
    rw [Polynomial.mem_nthRootsFinset hd] at hζ
    have hζ2 := hζ
    intro hζ0; rw [hζ0, zero_pow (Nat.pos_iff_ne_zero.mp hd)] at hζ2; exact ha0 hζ2.symm
  have hconst : ∏ ζ ∈ Polynomial.nthRootsFinset d a, (- PowerSeries.C ζ)
      = - PowerSeries.C a := by
    have h := w70_ps_prod_roots d hd a α hα hα0
    have hc := congrArg PowerSeries.constantCoeff h
    simp only [map_prod, map_sub, map_pow, PowerSeries.constantCoeff_X,
      PowerSeries.constantCoeff_C] at hc
    rw [zero_pow (Nat.pos_iff_ne_zero.mp hd), zero_sub] at hc
    have hcC := congrArg PowerSeries.C hc
    simpa using hcC
  have hstep : ∀ ζ ∈ Polynomial.nthRootsFinset d a,
      (1 : PowerSeries ℂ) - PowerSeries.C ζ * PowerSeries.X =
        (- PowerSeries.C ζ) * (PowerSeries.X - PowerSeries.C ζ⁻¹) := by
    intro ζ hζ
    have hζ0 := hroots_ne ζ hζ
    symm
    simp only [mul_sub, neg_mul, ← map_mul, mul_inv_cancel₀ hζ0, map_one]
    ring
  rw [Finset.prod_congr rfl hstep, Finset.prod_mul_distrib, hconst]
  have hbij : ∏ ζ ∈ Polynomial.nthRootsFinset d a,
        (PowerSeries.X - PowerSeries.C ζ⁻¹)
      = ∏ η ∈ Polynomial.nthRootsFinset d a⁻¹,
        (PowerSeries.X - PowerSeries.C η) := by
    apply Finset.prod_bij (fun ζ _ => ζ⁻¹)
    · intro ζ hζ
      rw [Polynomial.mem_nthRootsFinset hd] at hζ
      have hζ2 := hζ
      rw [Polynomial.mem_nthRootsFinset hd, inv_pow, hζ2]
    · intro ζ₁ h₁ ζ₂ h₂ h
      exact inv_injective h
    · intro η hη
      rw [Polynomial.mem_nthRootsFinset hd] at hη
      have hη2 := hη
      refine ⟨η⁻¹, ?_, by simp⟩
      rw [Polynomial.mem_nthRootsFinset hd, inv_pow, hη2, inv_inv]
    · intro ζ hζ; rfl
  rw [hbij, w70_ps_prod_roots d hd a⁻¹ α⁻¹ (by rw [inv_pow, hα]) (inv_ne_zero hα0)]
  rw [mul_sub]
  simp only [neg_mul, ← map_mul, mul_inv_cancel₀ ha0, map_one]
  ring

theorem w70_fiber_card {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (χ : AddChar G ℂ) (ζ : ℂ) (hζ : ζ ^ orderOf χ = 1) :
    ((Finset.univ.filter fun g => χ g = ζ).card : ℂ)
      = Fintype.card G / orderOf χ := by
  set d := orderOf χ with hd_def
  have hd : 0 < d := orderOf_pos χ
  have hζ0 : ζ ≠ 0 := by
    intro h; rw [h, zero_pow (Nat.pos_iff_ne_zero.mp hd)] at hζ; exact one_ne_zero hζ.symm
  have hχd : ∀ g, (χ g) ^ d = 1 := by
    intro g
    have h := congrArg (fun ψ : AddChar G ℂ => ψ g) (pow_orderOf_eq_one χ)
    simpa only [pow_apply, one_apply] using h
  have hgeom : ∀ g, (if χ g = ζ then (1 : ℂ) else 0)
      = (d : ℂ)⁻¹ * ∑ j ∈ Finset.range d, (ζ⁻¹ * χ g) ^ j := by
    intro g
    set ω := ζ⁻¹ * χ g with hω
    have hωd : ω ^ d = 1 := by
      rw [hω, mul_pow, inv_pow, hζ, hχd g, mul_one, inv_one]
    by_cases hω1 : ω = 1
    · have hχ : χ g = ζ := by
        have h2 := congrArg (ζ * ·) hω1
        simp only [hω] at h2
        rw [← mul_assoc, mul_inv_cancel₀ hζ0, one_mul, mul_one] at h2
        exact h2
      rw [if_pos hχ]
      have hsum : ∑ j ∈ Finset.range d, ω ^ j = d := by
        rw [hω1]; simp
      rw [hsum, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hd))]
    · have hχ : χ g ≠ ζ := by
        intro h; apply hω1; rw [hω, h, inv_mul_cancel₀ hζ0]
      rw [if_neg hχ]
      have hsum : ∑ j ∈ Finset.range d, ω ^ j = 0 := by
        have h := geom_sum_mul ω d
        rw [hωd, sub_self] at h
        exact (mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr hω1)
      rw [hsum, mul_zero]
  have hinner : ∀ j ∈ Finset.range d,
      (ζ⁻¹ : ℂ) ^ j * ∑ g, (χ ^ j) g
        = if j = 0 then (Fintype.card G : ℂ) else 0 := by
    intro j hj
    by_cases hj0 : j = 0
    · subst hj0; simp
    · have hne : χ ^ j ≠ 1 := by
        intro h
        have hdvd : d ∣ j := orderOf_dvd_iff_pow_eq_one.mpr h
        have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero hj0) hdvd
        have hjlt := Finset.mem_range.mp hj
        omega
      rw [if_neg hj0, AddChar.sum_eq_zero_of_ne_one hne, mul_zero]
  have hsum : (∑ g, (if χ g = ζ then (1 : ℂ) else 0))
      = (d : ℂ)⁻¹ * (Fintype.card G : ℂ) := by
    rw [Finset.sum_congr rfl (fun g _ => hgeom g)]
    calc ∑ g, ((d : ℂ)⁻¹ * ∑ j ∈ Finset.range d, (ζ⁻¹ * χ g) ^ j)
        = (d : ℂ)⁻¹ * ∑ j ∈ Finset.range d, ∑ g, (ζ⁻¹ * χ g) ^ j := by
          rw [← Finset.mul_sum, Finset.sum_comm]
      _ = (d : ℂ)⁻¹ * ∑ j ∈ Finset.range d, ζ⁻¹ ^ j * ∑ g, (χ ^ j) g := by
          congr 1
          apply Finset.sum_congr rfl
          intro j hj
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro g _
          rw [mul_pow, ← pow_apply]
      _ = (d : ℂ)⁻¹ * (Fintype.card G : ℂ) := by
          congr 1
          rw [Finset.sum_eq_single 0]
          · simp
          · intro j hj hj0
            rw [hinner j hj, if_neg hj0]
          · intro h0
            exact absurd (Finset.mem_range.mpr hd) h0
  have hcard : (∑ g, (if χ g = ζ then (1 : ℂ) else 0))
      = ((Finset.univ.filter fun g => χ g = ζ).card : ℂ) := by
    rw [Finset.sum_boole]
  rw [hcard] at hsum
  rw [hsum, div_eq_inv_mul, mul_comm]

theorem w70_prod_G_one_sub {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (χ : AddChar G ℂ) :
    ∏ g, (1 - PowerSeries.C (χ g) * PowerSeries.X)
      = (1 - PowerSeries.X ^ orderOf χ) ^ (Fintype.card G / orderOf χ) := by
  set d := orderOf χ with hd_def
  have hd : 0 < d := orderOf_pos χ
  have hdvd : d ∣ Fintype.card G := by
    have h := orderOf_dvd_card (x := χ)
    rw [AddChar.card_eq] at h
    exact h
  have hmaps : ∀ g ∈ (Finset.univ : Finset G),
      χ g ∈ Polynomial.nthRootsFinset d 1 := by
    intro g _
    rw [Polynomial.mem_nthRootsFinset hd]
    have h := congrArg (fun ψ : AddChar G ℂ => ψ g) (pow_orderOf_eq_one χ)
    simpa only [pow_apply, one_apply] using h
  have hfib : ∀ ζ ∈ Polynomial.nthRootsFinset d 1,
      (Finset.univ.filter fun g => χ g = ζ).card = Fintype.card G / d := by
    intro ζ hζ
    rw [Polynomial.mem_nthRootsFinset hd] at hζ
    have h := w70_fiber_card χ ζ hζ
    have hmul : (d : ℂ) * (Finset.univ.filter fun g => χ g = ζ).card
        = Fintype.card G := by
      rw [h, ← hd_def]
      exact mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hd.ne')
    have hnat : d * (Finset.univ.filter fun g => χ g = ζ).card = Fintype.card G := by
      exact_mod_cast hmul
    exact Nat.eq_div_of_mul_eq_right hd.ne' hnat
  calc ∏ g, (1 - PowerSeries.C (χ g) * PowerSeries.X)
      = ∏ ζ ∈ Polynomial.nthRootsFinset d 1,
          ∏ g ∈ Finset.univ.filter (fun g => χ g = ζ),
            (1 - PowerSeries.C (χ g) * PowerSeries.X) :=
        (Finset.prod_fiberwise_of_maps_to hmaps _).symm
    _ = ∏ ζ ∈ Polynomial.nthRootsFinset d 1,
          (1 - PowerSeries.C ζ * PowerSeries.X) ^ (Fintype.card G / d) := by
        apply Finset.prod_congr rfl
        intro ζ hζ
        rw [← hfib ζ hζ, ← Finset.prod_const]
        apply Finset.prod_congr rfl
        intro g hg
        rw [Finset.mem_filter] at hg
        rw [hg.2]
    _ = (∏ ζ ∈ Polynomial.nthRootsFinset d 1,
          (1 - PowerSeries.C ζ * PowerSeries.X)) ^ (Fintype.card G / d) := by
        rw [Finset.prod_pow]
    _ = (1 - PowerSeries.X ^ d) ^ (Fintype.card G / d) := by
        congr 1
        have h := w70_prod_roots_one_sub d hd 1 1 (one_pow d) one_ne_zero
        simpa using h

theorem w70_geom_inv (c : ℂ) :
    (1 - PowerSeries.C c * PowerSeries.X) *
      PowerSeries.mk (fun k => c ^ k) = 1 := by
  have hcoeff : ∀ i : ℕ,
      PowerSeries.coeff i (1 - PowerSeries.C c * PowerSeries.X)
        = if i = 0 then 1 else if i = 1 then -c else 0 := by
    intro i
    rcases i with _ | _ | i
    · simp
    · simp [PowerSeries.coeff_one, PowerSeries.coeff_C_mul_X_pow]
    · simp [PowerSeries.coeff_one, PowerSeries.coeff_C_mul_X_pow]
  apply PowerSeries.ext
  intro m
  rw [PowerSeries.coeff_one]
  by_cases hm : m = 0
  · subst hm
    simp [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ,
      hcoeff]
  · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm
    rw [if_neg hm]
    rw [PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    have hterm : ∀ i ∈ Finset.range (m + 1),
        PowerSeries.coeff i (1 - PowerSeries.C c * PowerSeries.X) *
          PowerSeries.coeff (m - i) (PowerSeries.mk fun k => c ^ k)
        = if i = 0 then c ^ m else if i = 1 then -c * c ^ (m - 1) else 0 := by
      intro i _
      simp only [hcoeff i, PowerSeries.coeff_mk]
      by_cases hi0 : i = 0
      · simp [hi0]
      · by_cases hi1 : i = 1
        · simp [hi0, hi1]
        · simp [hi0, hi1]
    rw [Finset.sum_congr rfl hterm]
    have hsub : ∑ i ∈ Finset.range (m + 1),
        (if i = 0 then c ^ m else if i = 1 then -c * c ^ (m - 1) else 0)
        = c ^ m + -c * c ^ (m - 1) := by
      have h : (∑ i ∈ ({0, 1} : Finset ℕ),
          (if i = 0 then c ^ m else if i = 1 then -c * c ^ (m - 1) else 0))
          = ∑ i ∈ Finset.range (m + 1),
            (if i = 0 then c ^ m else if i = 1 then -c * c ^ (m - 1) else 0) :=
        Finset.sum_subset (s₁ := ({0, 1} : Finset ℕ))
          (s₂ := Finset.range (m + 1))
        (by intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl <;> exact Finset.mem_range.mpr (by omega))
        (by intro x hx hx0
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx0
            push_neg at hx0
            rw [if_neg hx0.1, if_neg hx0.2])
      rw [← h, Finset.sum_insert (by simp), Finset.sum_singleton,
        if_pos rfl, if_neg (one_ne_zero), if_pos rfl]
    rw [hsub]
    have hpow : c ^ m = c * c ^ (m - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hm1, pow_succ]
      rw [mul_comm]
    rw [hpow]
    ring

theorem w70_addchar_map_sum {G : Type} [AddCommGroup G] [DecidableEq G]
    (χ : AddChar G ℂ) (f : G → G) (s : Finset G) :
    χ (∑ g ∈ s, f g) = ∏ g ∈ s, χ (f g) := by
  induction s using Finset.induction with
  | empty => simp [AddChar.map_zero_eq_one]
  | insert a s ha ih =>
      have hstep : χ (∑ g ∈ insert a s, f g)
          = χ (f a) * χ (∑ g ∈ s, f g) := by
        rw [Finset.sum_insert ha]
        exact χ.map_add_eq_mul' _ _
      rw [hstep, Finset.prod_insert ha, ih]

theorem w70_addchar_map_sum' {G : Type} [AddCommGroup G] [DecidableEq G]
    {ι : Type} [DecidableEq ι] (χ : AddChar G ℂ) (f : ι → G) (s : Finset ι) :
    χ (∑ i ∈ s, f i) = ∏ i ∈ s, χ (f i) := by
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, ← ih]
    exact χ.map_add_eq_mul' _ _

theorem w70_multiset_char_coeff {G : Type} [AddCommGroup G] [Fintype G]
    [DecidableEq G] (χ : AddChar G ℂ) (m : ℕ) :
    PowerSeries.coeff m (∏ g, PowerSeries.mk (fun k => (χ g) ^ k))
      = ∑ l ∈ (Finset.univ.finsuppAntidiag m),
        χ (∑ g, l g • g) := by
  rw [PowerSeries.coeff_prod]
  apply Finset.sum_congr rfl
  intro l hl
  simp only [PowerSeries.coeff_mk]
  symm
  rw [w70_addchar_map_sum χ (fun g => l g • g) Finset.univ]
  apply Finset.prod_congr rfl
  intro g _
  exact AddChar.map_nsmul_eq_pow χ (l g) g

theorem w70_geom_d_inv_b (d : ℕ) (hd : 0 < d) :
    (1 - PowerSeries.X ^ d) *
      PowerSeries.mk (fun k => if d ∣ k then (1 : ℂ) else 0) = 1 := by
  have h0d : (0 : ℕ) ≠ d := fun h => hd.ne' h.symm
  have hcoeff : ∀ i : ℕ,
      PowerSeries.coeff i (1 - PowerSeries.X ^ d)
        = if i = 0 then (1:ℂ) else if i = d then -1 else 0 := by
    intro i
    by_cases hi0 : i = 0
    · subst hi0
      simp [map_sub, PowerSeries.coeff_one, PowerSeries.coeff_X_pow, h0d, hd.ne']
    · by_cases hid : i = d
      · subst hid
        simp [map_sub, PowerSeries.coeff_one, PowerSeries.coeff_X_pow, hd.ne']
      · simp [map_sub, PowerSeries.coeff_one, PowerSeries.coeff_X_pow, hi0, hid]
  apply PowerSeries.ext
  intro m
  rw [PowerSeries.coeff_one]
  rw [PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have hterm : ∀ i ∈ Finset.range (m + 1),
      PowerSeries.coeff i (1 - PowerSeries.X ^ d) *
        PowerSeries.coeff (m - i)
          (PowerSeries.mk fun k => if d ∣ k then (1 : ℂ) else 0)
      = if i = 0 then (if d ∣ m then (1 : ℂ) else 0)
        else if i = d then - (if d ∣ m - d then (1 : ℂ) else 0) else 0 := by
    intro i _
    simp only [hcoeff i, PowerSeries.coeff_mk]
    by_cases hi0 : i = 0
    · subst hi0
      simp only [Nat.sub_zero, if_true, one_mul]
    · by_cases hid : i = d
      · subst hid
        rw [if_neg hi0, if_pos rfl, if_neg hi0, if_pos rfl, neg_one_mul]
      · rw [if_neg hi0, if_neg hid, if_neg hi0, if_neg hid, zero_mul]
  rw [Finset.sum_congr rfl hterm]
  by_cases hmd : m < d
  · have hsub : ∑ i ∈ Finset.range (m + 1),
        (if i = 0 then (if d ∣ m then (1 : ℂ) else 0)
          else if i = d then - (if d ∣ m - d then (1 : ℂ) else 0) else 0)
        = if d ∣ m then (1 : ℂ) else 0 := by
      have h : (∑ i ∈ ({0} : Finset ℕ),
          (if i = 0 then (if d ∣ m then (1 : ℂ) else 0)
            else if i = d then - (if d ∣ m - d then (1 : ℂ) else 0) else 0))
          = ∑ i ∈ Finset.range (m + 1),
            (if i = 0 then (if d ∣ m then (1 : ℂ) else 0)
              else if i = d then - (if d ∣ m - d then (1 : ℂ) else 0) else 0) :=
        Finset.sum_subset
          (by intro x hx; simp only [Finset.mem_singleton] at hx; subst hx
              exact Finset.mem_range.mpr (by omega))
          (by intro x hx hx0
              simp only [Finset.mem_singleton] at hx0
              rw [if_neg hx0]
              by_cases hid : x = d
              · subst hid
                have hxlt := Finset.mem_range.mp hx
                omega
              · rw [if_neg hid])
      rw [← h]
      simp
    rw [hsub]
    by_cases hm0 : m = 0
    · simp [hm0]
    · have hnot : ¬ d ∣ m := by
        intro hdv
        have := Nat.eq_zero_of_dvd_of_lt hdv hmd
        exact hm0 this
      rw [if_neg hnot, if_neg hm0]
  · have hle : d ≤ m := Nat.le_of_not_lt hmd
    have hsub : ∑ i ∈ Finset.range (m + 1),
        (if i = 0 then (if d ∣ m then (1 : ℂ) else 0)
          else if i = d then - (if d ∣ m - d then (1 : ℂ) else 0) else 0)
        = (if d ∣ m then (1 : ℂ) else 0)
          - (if d ∣ m - d then (1 : ℂ) else 0) := by
      have h : (∑ i ∈ ({0, d} : Finset ℕ),
          (if i = 0 then (if d ∣ m then (1 : ℂ) else 0)
            else if i = d then - (if d ∣ m - d then (1 : ℂ) else 0) else 0))
          = ∑ i ∈ Finset.range (m + 1),
            (if i = 0 then (if d ∣ m then (1 : ℂ) else 0)
              else if i = d then - (if d ∣ m - d then (1 : ℂ) else 0) else 0) :=
        Finset.sum_subset
          (by intro x hx
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl
              · exact Finset.mem_range.mpr (by omega)
              · exact Finset.mem_range.mpr (by omega))
          (by intro x hx hx0
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx0
              push_neg at hx0
              rw [if_neg hx0.1, if_neg hx0.2])
      rw [← h, Finset.sum_insert (by intro h0; rw [Finset.mem_singleton] at h0; exact hd.ne' h0.symm), Finset.sum_singleton,
        if_pos rfl, if_neg hd.ne', if_pos rfl]
      ring
    rw [hsub]
    have hm0 : m ≠ 0 := by omega
    rw [if_neg hm0]
    have heq : (d ∣ m) ↔ (d ∣ m - d) := by
      constructor
      · intro hdv; exact Nat.dvd_sub hdv (dvd_refl d)
      · intro hdv
        have h2 : m - d + d = m := Nat.sub_add_cancel hle
        have := Nat.dvd_add hdv (dvd_refl d)
        rwa [h2] at this
    by_cases hdv : d ∣ m
    · rw [if_pos hdv, if_pos (heq.mp hdv)]
      simp
    · rw [if_neg hdv, if_neg (fun h => hdv (heq.mpr h))]
      simp

theorem w70_multiset_char_formula {G : Type} [AddCommGroup G] [Fintype G]
    [DecidableEq G] (χ : AddChar G ℂ) (m : ℕ) :
    (∑ l ∈ (Finset.univ.finsuppAntidiag m), χ (∑ g, l g • g))
      = if orderOf χ ∣ m then
          (Nat.choose (Fintype.card G / orderOf χ + m / orderOf χ - 1)
            (m / orderOf χ) : ℂ) else 0 := by
  set d := orderOf χ with hd_def
  set N := Fintype.card G / d with hN_def
  have hd : 0 < d := orderOf_pos χ
  have hdvd : d ∣ Fintype.card G := by
    have h := orderOf_dvd_card (x := χ)
    rw [AddChar.card_eq] at h
    exact h
  have hNpos : 0 < N := Nat.div_pos (Nat.le_of_dvd (Fintype.card_pos) hdvd) hd
  have hA : (1 - PowerSeries.X ^ d) ^ N *
      (∏ g, PowerSeries.mk (fun k => (χ g) ^ k)) = 1 := by
    have h1 : ∏ g, ((1 - PowerSeries.C (χ g) * PowerSeries.X) *
        PowerSeries.mk (fun k => (χ g) ^ k)) = 1 := by
      simp [w70_geom_inv]
    rw [Finset.prod_mul_distrib] at h1
    rw [w70_prod_G_one_sub χ] at h1
    exact h1
  have hB : (1 - PowerSeries.X ^ d) ^ N *
      (PowerSeries.mk (fun k => if d ∣ k then (1 : ℂ) else 0)) ^ N = 1 := by
    rw [← mul_pow, w70_geom_d_inv_b d hd, one_pow]
  have hAB : (∏ g, PowerSeries.mk (fun k => (χ g) ^ k))
      = (PowerSeries.mk (fun k => if d ∣ k then (1 : ℂ) else 0)) ^ N := by
    symm
    calc (PowerSeries.mk (fun k => if d ∣ k then (1 : ℂ) else 0)) ^ N
        = (PowerSeries.mk (fun k => if d ∣ k then (1 : ℂ) else 0)) ^ N *
            ((1 - PowerSeries.X ^ d) ^ N *
              (∏ g, PowerSeries.mk (fun k => (χ g) ^ k))) := by
          rw [hA, mul_one]
      _ = (∏ g, PowerSeries.mk (fun k => (χ g) ^ k)) := by
          rw [← mul_assoc, mul_comm
            ((PowerSeries.mk (fun k => if d ∣ k then (1 : ℂ) else 0)) ^ N)
            ((1 - PowerSeries.X ^ d) ^ N), hB, one_mul]
  have hcoeff := w70_multiset_char_coeff χ m
  rw [← hcoeff, hAB, PowerSeries.coeff_pow]
  have hprod : ∀ l ∈ (Finset.range N).finsuppAntidiag m,
      (∏ i ∈ Finset.range N,
        PowerSeries.coeff (l i)
          (PowerSeries.mk fun k => if d ∣ k then (1 : ℂ) else 0))
      = if (∀ i ∈ Finset.range N, d ∣ l i) then 1 else 0 := by
    intro l _
    simp only [PowerSeries.coeff_mk]
    rw [Finset.prod_boole]
  rw [Finset.sum_congr rfl hprod, Finset.sum_boole]
  by_cases hdm : d ∣ m
  · rw [if_pos hdm]
    have hcard : (((Finset.range N).finsuppAntidiag m).filter
        (fun l => ∀ i ∈ Finset.range N, d ∣ l i)).card
        = Nat.choose (N + m / d - 1) (m / d) := by
      have hbij : (((Finset.range N).finsuppAntidiag m).filter
          (fun l => ∀ i ∈ Finset.range N, d ∣ l i)).card
          = ((Finset.range N).finsuppAntidiag (m / d)).card := by
        apply Finset.card_bij (fun l _ => l.mapRange (· / d) (by simp))
        · intro l hl
          rw [Finset.mem_filter, Finset.mem_finsuppAntidiag] at hl
          rw [Finset.mem_finsuppAntidiag]
          constructor
          · have hsum : ∑ i ∈ Finset.range N, l i / d = m / d := by
              have h1 : (∑ i ∈ Finset.range N, l i)
                  = d * (∑ i ∈ Finset.range N, l i / d) := by
                rw [Finset.mul_sum]
                apply Finset.sum_congr rfl
                intro i hi
                exact (Nat.mul_div_cancel' (hl.2 i hi)).symm
              rw [hl.1.1] at h1
              exact Nat.eq_div_of_mul_eq_right hd.ne' h1.symm
            exact hsum
          · exact Finset.Subset.trans Finsupp.support_mapRange hl.1.2
        · intro l₁ hl₁ l₂ hl₂ h
          rw [Finset.mem_filter, Finset.mem_finsuppAntidiag] at hl₁ hl₂
          apply Finsupp.ext
          intro i
          by_cases hi : i ∈ Finset.range N
          · have h1 : l₁ i = d * (l₁ i / d) :=
              (Nat.mul_div_cancel' (hl₁.2 i hi)).symm
            have h2 : l₂ i = d * (l₂ i / d) :=
              (Nat.mul_div_cancel' (hl₂.2 i hi)).symm
            have h3 : l₁ i / d = l₂ i / d := by
              have := congrFun (congrArg DFunLike.coe h) i
              simpa [Finsupp.mapRange_apply] using this
            rw [h1, h2, h3]
          · have h1 : l₁ i = 0 := Finsupp.notMem_support_iff.mp
              (fun hs => hi (hl₁.1.2 hs))
            have h2 : l₂ i = 0 := Finsupp.notMem_support_iff.mp
              (fun hs => hi (hl₂.1.2 hs))
            rw [h1, h2]
        · intro l' hl'
          rw [Finset.mem_finsuppAntidiag] at hl'
          refine ⟨l'.mapRange (d * ·) (by simp), ?_, ?_⟩
          · rw [Finset.mem_filter, Finset.mem_finsuppAntidiag]
            constructor
            · constructor
              · have hsum : ∑ i ∈ Finset.range N, (l'.mapRange (d * ·) (by simp)) i
                    = m := by
                  simp only [Finsupp.mapRange_apply]
                  rw [← Finset.mul_sum, hl'.1]
                  exact Nat.mul_div_cancel' hdm
                exact hsum
              · exact Finset.Subset.trans Finsupp.support_mapRange hl'.2
            · intro i hi
              exact dvd_mul_right d _
          · apply Finsupp.ext
            intro i
            simp only [Finsupp.mapRange_apply]
            exact Nat.mul_div_cancel_left _ hd
      rw [hbij, Finset.card_finsuppAntidiag_nat_eq_choose]
      simp [Finset.card_range]
    rw [hcard]
  · rw [if_neg hdm]
    have hempty : ((Finset.range N).finsuppAntidiag m).filter
        (fun l => ∀ i ∈ Finset.range N, d ∣ l i) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro l hl
      rw [Finset.mem_filter, Finset.mem_finsuppAntidiag] at hl
      have hdv : d ∣ m := by
        rw [← hl.1.1]
        exact Finset.dvd_sum (fun i hi => hl.2 i hi)
      exact hdm hdv
    rw [hempty]
    simp

theorem w70_count_multiset {G : Type} [AddCommGroup G] [Fintype G]
    [DecidableEq G] (m : ℕ) :
    (zeroSumSeqCount G m : ℚ) = (1 / (Fintype.card G + m : ℚ)) *
      ∑ d ∈ Nat.divisors (Nat.gcd (Fintype.card G) m),
        ((Finset.univ.filter fun χ : AddChar G ℂ => orderOf χ = d).card : ℚ) *
        (Nat.choose (Fintype.card G / d + m / d) (Fintype.card G / d) : ℚ) := by
  set n := Fintype.card G with hn_def
  have hn : 0 < n := Fintype.card_pos
  have horth : ∀ l ∈ ((Finset.univ : Finset G).finsuppAntidiag m),
      (∑ χ : AddChar G ℂ, χ (∑ g, l g • g))
        = if (∑ g, l g • g) = 0 then (Fintype.card G : ℂ) else 0 := by
    intro l _
    exact AddChar.sum_apply_eq_ite _
  have h1 : (zeroSumSeqCount G m : ℂ) = ∑ l ∈ ((Finset.univ : Finset G).finsuppAntidiag m),
      (if (∑ g, l g • g) = 0 then (1 : ℂ) else 0) := by
    unfold zeroSumSeqCount
    rw [Finset.sum_boole]
  have hC : (Fintype.card G : ℂ) * (zeroSumSeqCount G m : ℂ)
      = ∑ d ∈ Nat.divisors (Nat.gcd n m),
          ((Finset.univ.filter fun χ : AddChar G ℂ => orderOf χ = d).card : ℂ) *
          (Nat.choose (n / d + m / d - 1) (m / d) : ℂ) := by
    calc (Fintype.card G : ℂ) * (zeroSumSeqCount G m : ℂ)
        = ∑ l ∈ ((Finset.univ : Finset G).finsuppAntidiag m),
            (∑ χ : AddChar G ℂ, χ (∑ g, l g • g)) := by
          rw [h1, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro l hl
          rw [horth l hl]
          by_cases h : (∑ g, l g • g) = 0 <;> simp [h]
      _ = ∑ χ : AddChar G ℂ,
            ∑ l ∈ ((Finset.univ : Finset G).finsuppAntidiag m), χ (∑ g, l g • g) :=
          Finset.sum_comm
      _ = ∑ χ : AddChar G ℂ,
            (if orderOf χ ∣ m then
              (Nat.choose (n / orderOf χ + m / orderOf χ - 1)
                (m / orderOf χ) : ℂ) else 0) := by
          apply Finset.sum_congr rfl
          intro χ _
          rw [w70_multiset_char_formula χ m]
      _ = ∑ d ∈ Nat.divisors (Nat.gcd n m),
            ((Finset.univ.filter fun χ : AddChar G ℂ => orderOf χ = d).card : ℂ) *
            (Nat.choose (n / d + m / d - 1) (m / d) : ℂ) := by
          have hmaps : ∀ χ ∈ (Finset.univ : Finset (AddChar G ℂ)),
              orderOf χ ∈ Nat.divisors n := by
            intro χ _
            rw [Nat.mem_divisors]
            refine ⟨?_, hn.ne'⟩
            have h := orderOf_dvd_card (x := χ)
            rw [AddChar.card_eq] at h
            exact h
          rw [← Finset.sum_fiberwise_of_maps_to hmaps
            (fun χ => if orderOf χ ∣ m then
              (Nat.choose (n / orderOf χ + m / orderOf χ - 1)
                (m / orderOf χ) : ℂ) else 0)]
          have hfilter : (Nat.divisors n).filter (fun d => d ∣ m)
              = Nat.divisors (Nat.gcd n m) := by
            ext d
            simp only [Finset.mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff]
            constructor
            · rintro ⟨⟨hdn, hn0⟩, hdm⟩
              exact ⟨⟨hdn, hdm⟩, (Nat.gcd_pos_of_pos_left m hn).ne'⟩
            · rintro ⟨⟨hdn, hdm⟩, hg0⟩
              exact ⟨⟨hdn, by omega⟩, hdm⟩
          have hstep : ∀ d ∈ Nat.divisors n,
              (∑ χ ∈ Finset.univ.filter (fun χ : AddChar G ℂ => orderOf χ = d),
                (if orderOf χ ∣ m then
                  (Nat.choose (n / orderOf χ + m / orderOf χ - 1)
                    (m / orderOf χ) : ℂ) else 0))
              = if d ∣ m then
                  ((Finset.univ.filter fun χ : AddChar G ℂ => orderOf χ = d).card : ℂ) *
                  (Nat.choose (n / d + m / d - 1) (m / d) : ℂ) else 0 := by
            intro d hd
            by_cases hdm : d ∣ m
            · rw [if_pos hdm]
              have hterm : ∀ χ ∈ Finset.univ.filter
                  (fun χ : AddChar G ℂ => orderOf χ = d),
                  (if orderOf χ ∣ m then
                    (Nat.choose (n / orderOf χ + m / orderOf χ - 1)
                      (m / orderOf χ) : ℂ) else 0)
                  = (Nat.choose (n / d + m / d - 1) (m / d) : ℂ) := by
                intro χ hχ
                rw [Finset.mem_filter] at hχ
                rw [hχ.2, if_pos hdm]
              rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
            · rw [if_neg hdm]
              apply Finset.sum_eq_zero
              intro χ hχ
              rw [Finset.mem_filter] at hχ
              rw [hχ.2, if_neg hdm]
          rw [Finset.sum_congr rfl hstep, ← Finset.sum_filter, hfilter]
  have hchoose : ∀ d ∈ Nat.divisors (Nat.gcd n m),
      (Nat.choose (n / d + m / d - 1) (m / d) : ℂ)
        = (n : ℂ) / (n + m : ℂ) *
          (Nat.choose (n / d + m / d) (n / d) : ℂ) := by
    intro d hd
    have hd0 : 0 < d := Nat.pos_of_mem_divisors hd
    rw [Nat.mem_divisors] at hd
    have hdn : d ∣ n := (Nat.dvd_gcd_iff.mp hd.1).1
    have hdm : d ∣ m := (Nat.dvd_gcd_iff.mp hd.1).2
    set A := n / d with hA_def
    set B := m / d with hB_def
    have hA : 0 < A := Nat.div_pos (Nat.le_of_dvd hn hdn) hd0
    have hsum : n + m = d * (A + B) := by
      rw [mul_add, Nat.mul_div_cancel' hdn, Nat.mul_div_cancel' hdm]
    have e1 : (A + B) * Nat.choose (A + B - 1) B = A * Nat.choose (A + B) A := by
      have h := Nat.choose_mul_succ_eq (A + B - 1) B
      rw [Nat.sub_add_cancel (Nat.add_pos_left hA B), Nat.add_sub_cancel] at h
      have hsym : Nat.choose (A + B) B = Nat.choose (A + B) A := by
        rw [← Nat.choose_symm (Nat.le_add_left B A), Nat.add_sub_cancel]
      rw [hsym] at h
      rw [mul_comm (Nat.choose (A + B - 1) B) (A + B)] at h
      rw [mul_comm ((A + B).choose A) A] at h
      exact h
    have hkey : (n + m) * Nat.choose (A + B - 1) B = n * Nat.choose (A + B) A := by
      calc (n + m) * Nat.choose (A + B - 1) B
          = d * ((A + B) * Nat.choose (A + B - 1) B) := by
            rw [hsum, mul_assoc]
        _ = d * (A * Nat.choose (A + B) A) := by rw [e1]
        _ = n * Nat.choose (A + B) A := by
            rw [← mul_assoc, Nat.mul_div_cancel' hdn]
    have hC2 : ((n + m : ℂ)) * (Nat.choose (A + B - 1) B : ℂ)
        = (n : ℂ) * (Nat.choose (A + B) A : ℂ) := by
      exact_mod_cast hkey
    have hnm : (n + m : ℂ) ≠ 0 := by
      exact_mod_cast (Nat.add_pos_left hn m).ne'
    calc (Nat.choose (A + B - 1) B : ℂ)
        = (n : ℂ) * (Nat.choose (A + B) A : ℂ) / (n + m : ℂ) := by
          rw [eq_div_iff hnm, mul_comm]
          exact hC2
      _ = (n : ℂ) / (n + m : ℂ) * (Nat.choose (A + B) A : ℂ) := by
          rw [div_mul_eq_mul_div, mul_comm]
  have hC2 : (Fintype.card G : ℂ) * (zeroSumSeqCount G m : ℂ)
      = (n : ℂ) / (n + m : ℂ) *
        ∑ d ∈ Nat.divisors (Nat.gcd n m),
          ((Finset.univ.filter fun χ : AddChar G ℂ => orderOf χ = d).card : ℂ) *
          (Nat.choose (n / d + m / d) (n / d) : ℂ) := by
    rw [hC, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro d hd
    rw [hchoose d hd]
    ring
  have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hfinal : (zeroSumSeqCount G m : ℂ)
      = (1 / (n + m : ℂ)) *
        ∑ d ∈ Nat.divisors (Nat.gcd n m),
          ((Finset.univ.filter fun χ : AddChar G ℂ => orderOf χ = d).card : ℂ) *
          (Nat.choose (n / d + m / d) (n / d) : ℂ) := by
    have h := hC2
    have hnm : (n + m : ℂ) ≠ 0 := by
      exact_mod_cast (Nat.add_pos_left hn m).ne'
    field_simp at h ⊢
    have h2 : (Fintype.card G : ℂ) = (n : ℂ) := by rfl
    rw [h2] at h
    exact mul_left_cancel₀ hnC (by rw [← mul_assoc, h])
  apply_fun (Rat.cast : ℚ → ℂ) using Rat.cast_injective
  push_cast
  exact hfinal

theorem w70_phi_one {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] :
    ((Finset.univ.filter fun χ : AddChar G ℂ => orderOf χ = 1).card : ℚ) = 1 := by
  have hset : Finset.univ.filter (fun χ : AddChar G ℂ => orderOf χ = 1) = {1} := by
    ext χ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact orderOf_eq_one_iff
  rw [hset]
  simp

theorem w70_count_multiset_coprime {G : Type} [AddCommGroup G] [Fintype G]
    [DecidableEq G] (m : ℕ) (h : Nat.Coprime (Fintype.card G) m) :
    (zeroSumSeqCount G m : ℚ)
      = (Nat.choose (Fintype.card G + m) (Fintype.card G) : ℚ)
        / (Fintype.card G + m) := by
  rw [w70_count_multiset]
  have h1 : Nat.gcd (Fintype.card G) m = 1 := h
  rw [h1, Nat.divisors_one, Finset.sum_singleton, w70_phi_one, Nat.div_one,
    Nat.div_one]
  simp only [one_mul]
  rw [div_eq_mul_one_div]
  ring

theorem w70_cum_zmod (n ℓ : ℕ) [NeZero n] :
    ((Finset.univ.filter fun χ : AddChar (ZMod n) ℂ => χ ^ ℓ = 1).card)
      = Nat.gcd n ℓ := by
  have hgcd : 0 < Nat.gcd n ℓ := Nat.gcd_pos_of_pos_left ℓ (NeZero.pos n)
  have hcard : (Polynomial.nthRootsFinset (Nat.gcd n ℓ) (1 : ℂ)).card = Nat.gcd n ℓ :=
    IsPrimitiveRoot.card_nthRootsFinset
      (Complex.isPrimitiveRoot_exp (Nat.gcd n ℓ) hgcd.ne')
  rw [← hcard]
  have hpow1 : ∀ χ : AddChar (ZMod n) ℂ, (χ 1) ^ n = 1 := by
    intro χ
    have h2 : χ (n • (1 : ZMod n)) = 1 := by
      rw [nsmul_eq_mul, mul_one, ZMod.natCast_self]
      simp
    rwa [AddChar.map_nsmul_eq_pow] at h2
  have hpowgcd : ∀ χ : AddChar (ZMod n) ℂ, χ ^ ℓ = 1 → (χ 1) ^ Nat.gcd n ℓ = 1 := by
    intro χ hχ
    have hℓ : (χ 1) ^ ℓ = 1 := by
      have h := congrArg (fun ψ : AddChar (ZMod n) ℂ => ψ 1) hχ
      simpa only [pow_apply, one_apply] using h
    have hd1 : orderOf (χ 1) ∣ n := (orderOf_dvd_iff_pow_eq_one).mpr (hpow1 χ)
    have hd2 : orderOf (χ 1) ∣ ℓ := (orderOf_dvd_iff_pow_eq_one).mpr hℓ
    exact (orderOf_dvd_iff_pow_eq_one).mp (Nat.dvd_gcd hd1 hd2)
  have hζn : ∀ ζ : ℂ, ζ ^ Nat.gcd n ℓ = 1 → ζ ^ n = 1 := by
    intro ζ hζ
    obtain ⟨c, hc⟩ := Nat.gcd_dvd_left n ℓ
    rw [hc, pow_mul, hζ, one_pow]
  have hζℓ : ∀ ζ : ℂ, ζ ^ Nat.gcd n ℓ = 1 → ζ ^ ℓ = 1 := by
    intro ζ hζ
    obtain ⟨c, hc⟩ := Nat.gcd_dvd_right n ℓ
    rw [hc, pow_mul, hζ, one_pow]
  refine Finset.card_bij' (fun χ _ => χ 1)
    (fun ζ hζ => AddChar.zmodChar n (hζn ζ (by
      rw [Polynomial.mem_nthRootsFinset hgcd] at hζ
      exact hζ))) ?_ ?_ ?_ ?_
  · intro χ hχ
    rw [Finset.mem_filter] at hχ
    rw [Polynomial.mem_nthRootsFinset hgcd]
    exact hpowgcd χ hχ.2
  · intro ζ hζ
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    have hζgcd : ζ ^ Nat.gcd n ℓ = 1 := by
      rw [Polynomial.mem_nthRootsFinset hgcd] at hζ
      exact hζ
    have hζℓ' : ζ ^ ℓ = 1 := hζℓ ζ hζgcd
    apply AddChar.ext
    intro a
    rw [pow_apply, AddChar.zmodChar_apply, ← pow_mul, mul_comm a.val ℓ, pow_mul,
      hζℓ', one_pow, one_apply]
  · intro χ hχ
    apply AddChar.ext
    intro a
    rw [AddChar.zmodChar_apply]
    have key : χ a = (χ 1) ^ a.val := by
      conv_lhs => rw [show a = (a.val : ZMod n) from (ZMod.natCast_zmod_val a).symm]
      rw [show ((a.val : ZMod n)) = a.val • (1 : ZMod n) by
        rw [nsmul_eq_mul, mul_one], AddChar.map_nsmul_eq_pow]
    rw [key]
  · intro ζ hζ
    have hζgcd : ζ ^ Nat.gcd n ℓ = 1 := by
      rw [Polynomial.mem_nthRootsFinset hgcd] at hζ
      exact hζ
    rw [AddChar.zmodChar_apply]
    by_cases hn1 : n = 1
    · subst hn1
      have hζ1 : ζ = 1 := by
        have h := hζgcd
        rw [Nat.gcd_one_left] at h
        simpa using h
      rw [hζ1]
      simp
    · have hn0 : 0 < n := NeZero.pos n
      haveI : Fact (1 < n) := ⟨by omega⟩
      have h1v : (1 : ZMod n).val = 1 := by
        rw [ZMod.val_one]
      rw [h1v, pow_one]

def w70_piChar {r : ℕ} (n : Fin r → ℕ) (ψ : ∀ i, AddChar (ZMod (n i)) ℂ) :
    AddChar (∀ i, ZMod (n i)) ℂ where
  toFun x := ∏ i, ψ i (x i)
  map_zero_eq_one' := by simp
  map_add_eq_mul' := by
    intro x y
    show (∏ i, ψ i ((x + y) i)) = (∏ i, ψ i (x i)) * ∏ i, ψ i (y i)
    simp only [Pi.add_apply]
    have hfac : ∀ i ∈ Finset.univ,
        ψ i (x i + y i) = ψ i (x i) * ψ i (y i) := by
      intro i _
      exact (ψ i).map_add_eq_mul' (x i) (y i)
    rw [Finset.prod_congr rfl hfac, Finset.prod_mul_distrib]

theorem w70_cum_pi {r : ℕ} (n : Fin r → ℕ) [∀ i, NeZero (n i)] (ℓ : ℕ) :
    ((Finset.univ.filter fun χ : AddChar (∀ i, ZMod (n i)) ℂ => χ ^ ℓ = 1).card)
      = ∏ i, Nat.gcd (n i) ℓ := by
  have hcomp_pow : ∀ (φ : AddChar (∀ i, ZMod (n i)) ℂ) (i : Fin r),
      (φ.compAddMonoidHom (AddMonoidHom.single (fun i => ZMod (n i)) i)) ^ ℓ
        = (φ ^ ℓ).compAddMonoidHom
            (AddMonoidHom.single (fun i => ZMod (n i)) i) := by
    intro φ i
    apply AddChar.ext
    intro a
    show (φ ((AddMonoidHom.single (fun i => ZMod (n i)) i) a)) ^ ℓ
      = (φ ^ ℓ) ((AddMonoidHom.single (fun i => ZMod (n i)) i) a)
    rw [pow_apply]
  have hcard : (Finset.univ.pi (fun i => Finset.univ.filter
        fun ψ : AddChar (ZMod (n i)) ℂ => ψ ^ ℓ = 1)).card
      = ∏ i, Nat.gcd (n i) ℓ := by
    rw [Finset.card_pi]
    apply Finset.prod_congr rfl
    intro i _
    exact w70_cum_zmod (n i) ℓ
  rw [← hcard]
  refine Finset.card_bij'
    (fun χ _ i _ => χ.compAddMonoidHom (AddMonoidHom.single (fun i => ZMod (n i)) i))
    (fun f _ => w70_piChar n (fun i => f i (Finset.mem_univ i))) ?_ ?_ ?_ ?_
  · intro χ hχ
    rw [Finset.mem_filter] at hχ
    rw [Finset.mem_pi]
    intro i _
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [hcomp_pow χ i, hχ.2]
    apply AddChar.ext
    intro a
    rfl
  · intro f hf
    rw [Finset.mem_pi] at hf
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    apply AddChar.ext
    intro x
    rw [pow_apply]
    show (∏ i, (f i (Finset.mem_univ i)) (x i)) ^ ℓ
      = (1 : AddChar (∀ i, ZMod (n i)) ℂ) x
    rw [← Finset.prod_pow, one_apply]
    exact Finset.prod_eq_one (fun i _ => by
      have h1 : ((f i (Finset.mem_univ i)) ^ ℓ) (x i) = 1 := by
        have h2 := (Finset.mem_filter.mp (hf i (Finset.mem_univ i))).2
        rw [h2, one_apply]
      simpa only [pow_apply] using h1)
  · intro χ hχ
    apply AddChar.ext
    intro x
    show (∏ i, (χ.compAddMonoidHom
        (AddMonoidHom.single (fun i => ZMod (n i)) i)) (x i)) = χ x
    have hfac : ∀ i, (χ.compAddMonoidHom
          (AddMonoidHom.single (fun i => ZMod (n i)) i)) (x i)
        = χ (AddMonoidHom.single (fun i => ZMod (n i)) i (x i)) := fun i => rfl
    rw [Finset.prod_congr rfl (fun i _ => hfac i)]
    have hsum : (∑ i, AddMonoidHom.single (fun i => ZMod (n i)) i (x i)) = x := by
      funext j
      rw [Finset.sum_apply]
      simp only [AddMonoidHom.single_apply]
      rw [Finset.sum_pi_single]
      simp
    rw [← w70_addchar_map_sum' χ
      (fun i => AddMonoidHom.single (fun i => ZMod (n i)) i (x i)) Finset.univ, hsum]
  · intro f hf
    funext i hi
    apply AddChar.ext
    intro a
    show (∏ j, (f j (Finset.mem_univ j))
        ((AddMonoidHom.single (fun i => ZMod (n i)) i) a j)) = (f i hi) a
    rw [AddMonoidHom.single_apply]
    rw [Finset.prod_eq_single i]
    · simp [Pi.single_apply]
    · intro j _ hji
      simp [Pi.single_apply, hji]
    · simp

theorem w70_comp_pow {A B : Type} [AddCommGroup A] [AddCommGroup B]
    (φ : AddChar B ℂ) (f : A →+ B) (k : ℕ) :
    (φ.compAddMonoidHom f) ^ k = (φ ^ k).compAddMonoidHom f := by
  apply AddChar.ext
  intro a
  show (φ (f a)) ^ k = (φ ^ k) (f a)
  rw [pow_apply]

theorem w70_comp_one {A B : Type} [AddCommGroup A] [AddCommGroup B]
    (f : A →+ B) : (1 : AddChar B ℂ).compAddMonoidHom f = 1 := by
  apply AddChar.ext
  intro a
  rfl

theorem w70_orderOf_comp_equiv {A B : Type} [AddCommGroup A] [AddCommGroup B]
    (φ : AddChar B ℂ) (e : A ≃+ B) :
    orderOf (φ.compAddMonoidHom e.toAddMonoidHom) = orderOf φ := by
  apply dvd_antisymm
  · rw [orderOf_dvd_iff_pow_eq_one, w70_comp_pow, pow_orderOf_eq_one, w70_comp_one]
  · rw [orderOf_dvd_iff_pow_eq_one]
    have h1 : ((φ.compAddMonoidHom e.toAddMonoidHom)
        ^ orderOf (φ.compAddMonoidHom e.toAddMonoidHom)) = 1 :=
      pow_orderOf_eq_one _
    rw [w70_comp_pow] at h1
    apply AddChar.ext
    intro a
    have ha : a = e.toAddMonoidHom (e.symm.toAddMonoidHom a) := by simp
    rw [ha]
    have h2 := congrArg (fun ψ : AddChar A ℂ => ψ (e.symm.toAddMonoidHom a)) h1
    exact h2

theorem w70_phi_transfer {G G' : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
    [AddCommGroup G'] [Fintype G'] [DecidableEq G'] (e : G ≃+ G') (d : ℕ) :
    ((Finset.univ.filter fun χ : AddChar G ℂ => orderOf χ = d).card)
      = ((Finset.univ.filter fun χ : AddChar G' ℂ => orderOf χ = d).card) := by
  refine Finset.card_bij'
    (fun χ _ => χ.compAddMonoidHom e.symm.toAddMonoidHom)
    (fun χ _ => χ.compAddMonoidHom e.toAddMonoidHom) ?_ ?_ ?_ ?_
  · intro χ hχ
    rw [Finset.mem_filter] at hχ
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [w70_orderOf_comp_equiv χ e.symm]
    exact hχ.2
  · intro χ hχ
    rw [Finset.mem_filter] at hχ
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [w70_orderOf_comp_equiv χ e]
    exact hχ.2
  · intro χ hχ
    apply AddChar.ext
    intro a
    show χ (e.symm (e a)) = χ a
    rw [AddEquiv.symm_apply_apply]
  · intro χ hχ
    apply AddChar.ext
    intro a
    show χ (e (e.symm a)) = χ a
    rw [AddEquiv.apply_symm_apply]

theorem w70_phi_cum {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (ℓ : ℕ) (hℓ : 0 < ℓ) :
    ((Finset.univ.filter fun χ : AddChar G ℂ => χ ^ ℓ = 1).card)
      = ∑ d ∈ Nat.divisors ℓ,
          (Finset.univ.filter fun χ : AddChar G ℂ => orderOf χ = d).card := by
  have h1 : (Finset.univ.filter fun χ : AddChar G ℂ => χ ^ ℓ = 1)
      = Finset.univ.filter fun χ : AddChar G ℂ => orderOf χ ∣ ℓ := by
    apply Finset.filter_congr
    intro χ _
    exact orderOf_dvd_iff_pow_eq_one.symm
  have hbi : (Finset.univ.filter fun χ : AddChar G ℂ => orderOf χ ∣ ℓ)
      = (Nat.divisors ℓ).biUnion
          (fun d => Finset.univ.filter fun χ : AddChar G ℂ => orderOf χ = d) := by
    ext χ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Nat.mem_divisors]
    constructor
    · intro h
      exact ⟨orderOf χ, ⟨h, hℓ.ne'⟩, rfl⟩
    · rintro ⟨d, ⟨hd, -⟩, hχ⟩
      rw [hχ]
      exact hd
  have hdisj : Set.PairwiseDisjoint (Nat.divisors ℓ : Set ℕ)
      (fun d => Finset.univ.filter fun χ : AddChar G ℂ => orderOf χ = d) := by
    intro d hd e he hde
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro χ hχ1 hχ2
    rw [Finset.mem_filter] at hχ1 hχ2
    exact hde (hχ1.2.symm.trans hχ2.2)
  rw [h1, hbi, Finset.card_biUnion hdisj]

theorem w70_phi_eq_of_cum_eq {G H : Type} [AddCommGroup G] [Fintype G]
    [DecidableEq G] [AddCommGroup H] [Fintype H] [DecidableEq H] (d : ℕ) :
    (∀ ℓ ∈ Nat.divisors d,
      ((Finset.univ.filter fun χ : AddChar G ℂ => χ ^ ℓ = 1).card)
        = ((Finset.univ.filter fun χ : AddChar H ℂ => χ ^ ℓ = 1).card)) →
    ((Finset.univ.filter fun χ : AddChar G ℂ => orderOf χ = d).card)
      = ((Finset.univ.filter fun χ : AddChar H ℂ => orderOf χ = d).card) := by
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro h
    by_cases hd0 : d = 0
    · subst hd0
      have hpos : ∀ χ : AddChar G ℂ, 0 < orderOf χ :=
        fun χ => Nat.pos_of_dvd_of_pos orderOf_dvd_card (Fintype.card_pos)
      have hpos' : ∀ χ : AddChar H ℂ, 0 < orderOf χ :=
        fun χ => Nat.pos_of_dvd_of_pos orderOf_dvd_card (Fintype.card_pos)
      rw [Finset.filter_false_of_mem (fun χ _ => (hpos χ).ne'),
        Finset.filter_false_of_mem (fun χ _ => (hpos' χ).ne')]
      rfl
    · have hdpos : 0 < d := Nat.pos_of_ne_zero hd0
      have hsumG := w70_phi_cum (G := G) d hdpos
      have hsumH := w70_phi_cum (G := H) d hdpos
      have hmem : d ∈ Nat.divisors d := Nat.mem_divisors.mpr ⟨dvd_refl d, hd0⟩
      rw [← Finset.sum_erase_add _ _ hmem] at hsumG hsumH
      have hprop : ∀ ℓ ∈ (Nat.divisors d).erase d,
          ((Finset.univ.filter fun χ : AddChar G ℂ => orderOf χ = ℓ).card)
            = ((Finset.univ.filter fun χ : AddChar H ℂ => orderOf χ = ℓ).card) := by
        intro ℓ hℓ
        rw [Finset.mem_erase] at hℓ
        have hℓd : ℓ ∣ d :=
          (Nat.mem_divisors.mp hℓ.2).1
        have hℓlt : ℓ < d :=
          Nat.lt_of_le_of_ne (Nat.le_of_dvd hdpos hℓd) hℓ.1
        exact ih ℓ hℓlt (fun k hk => h k (Nat.mem_divisors.mpr
          ⟨Nat.dvd_trans (Nat.mem_divisors.mp hk).1 hℓd, hd0⟩))
      have hC : ((Finset.univ.filter fun χ : AddChar G ℂ => χ ^ d = 1).card)
          = ((Finset.univ.filter fun χ : AddChar H ℂ => χ ^ d = 1).card) :=
        h d hmem
      have hsum : (∑ ℓ ∈ (Nat.divisors d).erase d,
            (Finset.univ.filter fun χ : AddChar G ℂ => orderOf χ = ℓ).card)
          = (∑ ℓ ∈ (Nat.divisors d).erase d,
            (Finset.univ.filter fun χ : AddChar H ℂ => orderOf χ = ℓ).card) :=
        Finset.sum_congr rfl hprop
      omega

theorem prove_claim_2 : Audit.A8665.claim_2 := by
  intro n m r _ _ hδ
  have hcardG : Fintype.card (Fin r → ZMod n) = n ^ r := by
    simp [Fintype.card_pi, ZMod.card]
  have hcardH : Fintype.card (Fin r → ZMod m) = m ^ r := by
    simp [Fintype.card_pi, ZMod.card]
  apply_fun (Nat.cast : ℕ → ℚ) using Nat.cast_injective
  rw [w70_count_multiset (G := Fin r → ZMod n) (m := Fintype.card (Fin r → ZMod m)),
    w70_count_multiset (G := Fin r → ZMod m) (m := Fintype.card (Fin r → ZMod n)),
    hcardG, hcardH]
  have hsum : (∑ d ∈ Nat.divisors (Nat.gcd (n ^ r) (m ^ r)),
        ((Finset.univ.filter fun χ : AddChar (Fin r → ZMod n) ℂ => orderOf χ = d).card : ℚ) *
        (Nat.choose (n ^ r / d + m ^ r / d) (n ^ r / d) : ℚ))
      = (∑ d ∈ Nat.divisors (Nat.gcd (m ^ r) (n ^ r)),
        ((Finset.univ.filter fun χ : AddChar (Fin r → ZMod m) ℂ => orderOf χ = d).card : ℚ) *
        (Nat.choose (m ^ r / d + n ^ r / d) (m ^ r / d) : ℚ)) := by
    rw [Nat.gcd_comm (m ^ r) (n ^ r)]
    apply Finset.sum_congr rfl
    intro d hd
    have hbin : (Nat.choose (n ^ r / d + m ^ r / d) (n ^ r / d) : ℚ)
        = (Nat.choose (m ^ r / d + n ^ r / d) (m ^ r / d) : ℚ) := by
      rw [add_comm (n ^ r / d) (m ^ r / d)]
      congr 1
      exact Nat.choose_symm_add.symm
    rw [hbin]
    congr 1
    have hphi : ((Finset.univ.filter
          fun χ : AddChar (Fin r → ZMod n) ℂ => orderOf χ = d).card)
        = ((Finset.univ.filter
          fun χ : AddChar (Fin r → ZMod m) ℂ => orderOf χ = d).card) := by
      apply w70_phi_eq_of_cum_eq
      intro ℓ hℓ
      have hℓd : ℓ ∣ d := (Nat.mem_divisors.mp hℓ).1
      have hdn : ℓ ∣ Nat.gcd (n ^ r) (m ^ r) :=
        Nat.dvd_trans hℓd (Nat.mem_divisors.mp hd).1
      have hℓn : ℓ ∣ n ^ r := Nat.dvd_trans hdn (Nat.gcd_dvd_left _ _)
      have hℓm : ℓ ∣ m ^ r := Nat.dvd_trans hdn (Nat.gcd_dvd_right _ _)
      have hgcd : Nat.gcd n ℓ = Nat.gcd m ℓ := by
        apply Nat.dvd_antisymm
        · apply Nat.dvd_gcd _ (Nat.gcd_dvd_right n ℓ)
          have ha1 : Nat.gcd n ℓ ∣ n := Nat.gcd_dvd_left n ℓ
          have ha2 : Nat.gcd n ℓ ∣ m ^ r := Nat.dvd_trans (Nat.gcd_dvd_right n ℓ) hℓm
          have ha3 : Nat.gcd n ℓ ∣ Nat.gcd n (m ^ r) := Nat.dvd_gcd ha1 ha2
          rw [hδ] at ha3
          exact Nat.dvd_trans ha3 (Nat.gcd_dvd_right (n ^ r) m)
        · apply Nat.dvd_gcd _ (Nat.gcd_dvd_right m ℓ)
          have ha1 : Nat.gcd m ℓ ∣ m := Nat.gcd_dvd_left m ℓ
          have ha2 : Nat.gcd m ℓ ∣ n ^ r := Nat.dvd_trans (Nat.gcd_dvd_right m ℓ) hℓn
          have ha3 : Nat.gcd m ℓ ∣ Nat.gcd (n ^ r) m := Nat.dvd_gcd ha2 ha1
          rw [← hδ] at ha3
          exact Nat.dvd_trans ha3 (Nat.gcd_dvd_left n (m ^ r))
      have hCG : ((Finset.univ.filter
            fun χ : AddChar (Fin r → ZMod n) ℂ => χ ^ ℓ = 1).card)
          = (Nat.gcd n ℓ) ^ r := by
        rw [w70_cum_pi (fun _ => n) ℓ]
        simp [Finset.prod_const]
      have hCH : ((Finset.univ.filter
            fun χ : AddChar (Fin r → ZMod m) ℂ => χ ^ ℓ = 1).card)
          = (Nat.gcd m ℓ) ^ r := by
        rw [w70_cum_pi (fun _ => m) ℓ]
        simp [Finset.prod_const]
      rw [hCG, hCH, hgcd]
    exact_mod_cast hphi
  rw [hsum, add_comm ((n ^ r : ℕ) : ℚ) ((m ^ r : ℕ) : ℚ)]

theorem w70_phi_one_nat {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] :
    (Finset.univ.filter fun χ : AddChar G ℂ => orderOf χ = 1).card = 1 := by
  have hset : Finset.univ.filter (fun χ : AddChar G ℂ => orderOf χ = 1) = {1} := by
    ext χ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact orderOf_eq_one_iff
  rw [hset, Finset.card_singleton]

theorem w70_phi_prime {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {p : ℕ} (hp : Nat.Prime p) :
    ((Finset.univ.filter fun χ : AddChar G ℂ => orderOf χ = p).card)
      = ((Finset.univ.filter fun χ : AddChar G ℂ => χ ^ p = 1).card) - 1 := by
  have hsum := w70_phi_cum (G := G) p hp.pos
  rw [hp.divisors, Finset.sum_pair hp.one_lt.ne, w70_phi_one_nat] at hsum
  omega

theorem prove_claim_5 : Audit.A8665.claim_5 := by
  intro r n G _ _ _ p _ he h1n hchain hp
  obtain ⟨e⟩ := he
  haveI : ∀ i, NeZero (n i) := fun i => ⟨by have hi := h1n i; omega⟩
  have hcard : Fintype.card G = ∏ i, n i := by
    rw [Fintype.card_congr e.toEquiv, Fintype.card_pi]
    apply Finset.prod_congr rfl
    intro i _
    exact ZMod.card (n i)
  set N := Fintype.card G with hN_def
  have hphiGp : ((Finset.univ.filter fun χ : AddChar G ℂ => orderOf χ = p).card)
      = (∏ i, Nat.gcd (n i) p) - 1 := by
    rw [w70_phi_transfer e p, w70_phi_prime hp, w70_cum_pi n p]
  have hphiHp : ((Finset.univ.filter fun χ : AddChar (ZMod p) ℂ => orderOf χ = p).card)
      = p - 1 := by
    rw [w70_phi_prime hp, w70_cum_zmod p p]
    simp [Nat.gcd_self]
  have hsumG : ∑ d ∈ Nat.divisors (Nat.gcd N p),
        ((Finset.univ.filter fun χ : AddChar G ℂ => orderOf χ = d).card : ℚ) *
        (Nat.choose (N / d + p / d) (N / d) : ℚ)
      = (Nat.choose (N + p) N : ℚ)
        + (if p ∣ N then
            ((Finset.univ.filter fun χ : AddChar G ℂ => orderOf χ = p).card : ℚ) *
            ((N / p + 1 : ℕ) : ℚ) else 0) := by
    by_cases hpN : p ∣ N
    · have h1 : Nat.gcd N p = p := by
        rw [Nat.gcd_comm]
        exact Nat.gcd_eq_left hpN
      rw [h1, hp.divisors, Finset.sum_pair hp.one_lt.ne, w70_phi_one,
        Nat.div_one, Nat.div_one, Nat.div_self hp.pos, Nat.choose_succ_self_right,
        if_pos hpN]
      rw [one_mul]
    · have h1 : Nat.gcd N p = 1 :=
        (hp.coprime_iff_not_dvd.mpr hpN).symm
      rw [h1, Nat.divisors_one, Finset.sum_singleton, w70_phi_one, Nat.div_one,
        Nat.div_one, if_neg hpN]
      simp only [one_mul, add_zero]
  have hsumH : ∑ d ∈ Nat.divisors (Nat.gcd p N),
        ((Finset.univ.filter fun χ : AddChar (ZMod p) ℂ => orderOf χ = d).card : ℚ) *
        (Nat.choose (p / d + N / d) (p / d) : ℚ)
      = (Nat.choose (p + N) p : ℚ)
        + (if p ∣ N then ((p - 1 : ℕ) : ℚ) * ((N / p + 1 : ℕ) : ℚ) else 0) := by
    by_cases hpN : p ∣ N
    · have h1 : Nat.gcd p N = p := Nat.gcd_eq_left hpN
      rw [h1, hp.divisors, Finset.sum_pair hp.one_lt.ne, w70_phi_one,
        Nat.div_one, Nat.div_one, Nat.div_self hp.pos, Nat.choose_one_right,
        add_comm (1 : ℕ) (N / p), if_pos hpN]
      rw [hphiHp, one_mul]
    · have h1 : Nat.gcd p N = 1 := hp.coprime_iff_not_dvd.mpr hpN
      rw [h1, Nat.divisors_one, Finset.sum_singleton, w70_phi_one, Nat.div_one,
        Nat.div_one, if_neg hpN]
      simp only [one_mul, add_zero]
  have hcountG : (zeroSumSeqCount G p : ℚ)
      = (1 / (N + p : ℚ)) *
        ((Nat.choose (N + p) N : ℚ)
          + (if p ∣ N then
              ((Finset.univ.filter fun χ : AddChar G ℂ => orderOf χ = p).card : ℚ) *
              ((N / p + 1 : ℕ) : ℚ) else 0)) := by
    rw [w70_count_multiset, hsumG]
  have hcountH : (zeroSumSeqCount (ZMod p) N : ℚ)
      = (1 / (N + p : ℚ)) *
        ((Nat.choose (N + p) N : ℚ)
          + (if p ∣ N then ((p - 1 : ℕ) : ℚ) * ((N / p + 1 : ℕ) : ℚ) else 0)) := by
    rw [w70_count_multiset, ZMod.card p, hsumH]
    rw [add_comm (p : ℚ) (N : ℚ)]
    congr 1
    rw [add_comm p N, Nat.choose_symm_add]
  have hkey : (zeroSumSeqCount G p = zeroSumSeqCount (ZMod p) N)
      ↔ (if p ∣ N then
          ((Finset.univ.filter fun χ : AddChar G ℂ => orderOf χ = p).card : ℚ)
            = ((p - 1 : ℕ) : ℚ) else True) := by
    constructor
    · intro heq
      have heqQ : (zeroSumSeqCount G p : ℚ) = (zeroSumSeqCount (ZMod p) N : ℚ) := by
        exact_mod_cast heq
      rw [hcountG, hcountH] at heqQ
      have hD : (N + p : ℚ) ≠ 0 := by
        have : 0 < N + p := by
          rw [hN_def]
          exact Nat.add_pos_left (Fintype.card_pos) p
        exact_mod_cast this.ne'
      have hB : ((N / p + 1 : ℕ) : ℚ) ≠ 0 := by
        have hpos : (0 : ℚ) < ((N / p + 1 : ℕ) : ℚ) := by
          exact_mod_cast (Nat.succ_pos (N / p))
        exact hpos.ne'
      by_cases hpN : p ∣ N
      · simp only [if_pos hpN] at heqQ ⊢
        have h2 := mul_left_cancel₀ (one_div_ne_zero hD) heqQ
        have h3 := add_left_cancel h2
        exact mul_right_cancel₀ hB h3
      · rw [if_neg hpN]
        trivial
    · intro hif
      by_cases hpN : p ∣ N
      · rw [if_pos hpN] at hif
        have heqQ : (zeroSumSeqCount G p : ℚ) = (zeroSumSeqCount (ZMod p) N : ℚ) := by
          rw [hcountG, hcountH, hif]
        exact_mod_cast heqQ
      · have heqQ : (zeroSumSeqCount G p : ℚ) = (zeroSumSeqCount (ZMod p) N : ℚ) := by
          rw [hcountG, hcountH, if_neg hpN, if_neg hpN]
        exact_mod_cast heqQ
  have hphiiff : (if p ∣ N then
        ((Finset.univ.filter fun χ : AddChar G ℂ => orderOf χ = p).card : ℚ)
          = ((p - 1 : ℕ) : ℚ) else True)
      ↔ Nat.Coprime (∏ i ∈ Finset.univ.filter (fun i : Fin r => i.val + 1 < r),
          n i) p := by
    by_cases hpN : p ∣ N
    · rw [if_pos hpN]
      have hprodpos : 0 < ∏ i, Nat.gcd (n i) p := by
        apply Finset.prod_pos
        intro i _
        exact Nat.gcd_pos_of_pos_left p (by have := h1n i; omega)
      have hphiQ : ((Finset.univ.filter fun χ : AddChar G ℂ => orderOf χ = p).card : ℚ)
          = ((∏ i, Nat.gcd (n i) p : ℕ) : ℚ) - 1 := by
        rw [hphiGp]
        exact Nat.cast_sub hprodpos
      constructor
      · intro hφ
        have hpp : ((p - 1 : ℕ) : ℚ) = (p : ℚ) - 1 := Nat.cast_sub hp.one_le
        rw [hphiQ, hpp] at hφ
        have hprod : (∏ i, Nat.gcd (n i) p) = p := by
          have hφ' : ((∏ i, Nat.gcd (n i) p : ℕ) : ℚ) = (p : ℚ) := by linarith
          exact_mod_cast hφ'
        by_contra hcop
        have hdvd : p ∣ ∏ i ∈ Finset.univ.filter (fun i : Fin r => i.val + 1 < r), n i := by
          by_contra hnd
          exact hcop ((hp.coprime_iff_not_dvd.mpr hnd).symm)
        rw [Prime.dvd_finsetProd_iff hp.prime (fun i => n i)] at hdvd
        obtain ⟨i, hi, hpi⟩ := hdvd
        rw [Finset.mem_filter] at hi
        have hi2 : i.val + 1 < r := hi.2
        have hlast : p ∣ n ⟨r - 1, by omega⟩ := by
          apply Nat.dvd_trans hpi
          apply hchain
          show i.val ≤ r - 1
          omega
        have hne : i ≠ ⟨r - 1, by omega⟩ := by
          intro hcon
          have : i.val = r - 1 := by rw [hcon]
          omega
        have hgcdi : Nat.gcd (n i) p = p := Nat.gcd_eq_right hpi
        have hgcdj : Nat.gcd (n ⟨r - 1, by omega⟩) p = p := Nat.gcd_eq_right hlast
        have hle : p * p ≤ ∏ j, Nat.gcd (n j) p := by
          have hsub : ({i, ⟨r - 1, by omega⟩} : Finset (Fin r)) ⊆ Finset.univ :=
            Finset.subset_univ _
          have hprod2 : (∏ j ∈ ({i, ⟨r - 1, by omega⟩} : Finset (Fin r)),
                Nat.gcd (n j) p) ≤ ∏ j, Nat.gcd (n j) p :=
            Finset.prod_le_prod_of_subset_of_one_le' hsub (by
              intro j _ _
              exact Nat.gcd_pos_of_pos_left p (by have := h1n j; omega))
          rw [Finset.prod_pair hne, hgcdi, hgcdj] at hprod2
          exact hprod2
        have hle2 : p * p ≤ p := by
          rw [hprod] at hle
          exact hle
        have hp2 : 2 ≤ p := hp.two_le
        nlinarith
      · intro hcop
        have hndvd : ∀ i ∈ Finset.univ.filter (fun i : Fin r => i.val + 1 < r),
            ¬ p ∣ n i := by
          intro i hi hpi
          exact (hp.coprime_iff_not_dvd.mp hcop.symm)
            (Nat.dvd_trans hpi (Finset.dvd_prod_of_mem (fun i => n i) hi))
        obtain ⟨i0, -, hpi0⟩ := (Prime.dvd_finsetProd_iff hp.prime (fun i => n i)).mp
          (by rw [← hcard]; exact hpN)
        have hlast0 : i0.val + 1 = r := by
          by_contra hcon
          have : i0.val + 1 < r := by
            have := i0.2
            omega
          exact hndvd i0 (Finset.mem_filter.mpr ⟨Finset.mem_univ i0, this⟩) hpi0
        have hprod : (∏ i, Nat.gcd (n i) p) = p := by
          rw [Finset.prod_eq_single i0]
          · exact Nat.gcd_eq_right hpi0
          · intro j _ hji
            have hj : j.val + 1 < r := by
              by_contra hcon
              have : j = i0 := by
                ext
                have := j.2
                omega
              exact hji this
            have hnd : ¬ p ∣ n j := hndvd j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)
            have h1 : Nat.gcd (n j) p = 1 ∨ Nat.gcd (n j) p = p :=
              hp.eq_one_or_self_of_dvd _ (Nat.gcd_dvd_right (n j) p)
            rcases h1 with h1 | h1
            · exact h1
            · exact absurd (h1 ▸ Nat.gcd_dvd_left (n j) p) hnd
          · intro hmem
            exact absurd (Finset.mem_univ i0) hmem
        rw [hphiQ, hprod]
        exact (Nat.cast_sub hp.one_le).symm
    · rw [if_neg hpN]
      refine ⟨fun _ => ?_, fun _ => trivial⟩
      have hcop : Nat.Coprime (∏ i ∈ Finset.univ.filter (fun i : Fin r => i.val + 1 < r),
          n i) p := by
        apply Nat.Coprime.symm
        rw [hp.coprime_iff_not_dvd]
        intro hdvd
        rw [Prime.dvd_finsetProd_iff hp.prime (fun i => n i)] at hdvd
        obtain ⟨i, -, hpi⟩ := hdvd
        have : p ∣ N := by
          rw [hcard]
          exact Nat.dvd_trans hpi (Finset.dvd_prod_of_mem (fun i => n i) (Finset.mem_univ i))
        exact hpN this
      exact hcop
  rw [hkey, hphiiff]

end Sub.S9314
