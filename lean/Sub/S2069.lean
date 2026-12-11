import Mathlib
import Audit.A1633

set_option autoImplicit false

namespace Sub.S2069

theorem char_standard (K : Type) [Field K] [Fintype K] [DecidableEq K] (x : K) :
    Audit.A1633.quadChar x = quadraticChar K x := by
  simp only [Audit.A1633.quadChar, quadraticChar_apply, quadraticCharFun]
  split_ifs <;> rfl

theorem char_neg_square_criterion (K : Type) [Field K] [Fintype K] [DecidableEq K]
    (hm : quadraticChar K (-1) = -1) (x : K) :
    Audit.A1633.quadChar x = -1 ↔ IsSquare (-x) ∧ x ≠ 0 := by
  classical
  rw [char_standard]
  constructor
  · intro h
    have hx : x ≠ 0 := by
      intro hx
      simp [hx] at h
    refine ⟨(quadraticChar_one_iff_isSquare (neg_ne_zero.mpr hx)).mp ?_, hx⟩
    rw [← neg_one_mul, map_mul, hm, h]
    norm_num
  · rintro ⟨hs, hx⟩
    have h := (quadraticChar_one_iff_isSquare (neg_ne_zero.mpr hx)).mpr hs
    rw [← neg_one_mul, map_mul, hm] at h
    linarith

set_option maxHeartbeats 800000 in
theorem char_algebra_criterion (K : Type) [Field K] [Fintype K] [DecidableEq K]
    (hm : quadraticChar K (-1) = -1) (h2 : (2 : K) ≠ 0)
    (u s t r : K) (hu : u ≠ 0) (hs0 : s ≠ 0) (hr0 : r ≠ 0)
    (hs : s ^ 2 = 1 - u ^ 2) (hr : r ^ 2 = t ^ 2 - 4 * t + 4 * u ^ 2) :
    (Audit.A1633.quadChar (2 * u ^ 2 - t + u * r) = -1 ∧
      Audit.A1633.quadChar (2 * u ^ 2 - t - u * r) = -1) ↔
      Audit.A1633.quadChar (2 * t * (1 + s) - 4 * u ^ 2) = 1 := by
  classical
  let w := 2 * t * (1 + s) - 4 * u ^ 2
  have hwprod : w * (2 * t * (1 - s) - 4 * u ^ 2) = (2 * u * r) ^ 2 := by
    dsimp [w]
    linear_combination -4 * t ^ 2 * hs - 4 * u ^ 2 * hr
  have hw0 : w ≠ 0 := by
    intro h
    rw [h, zero_mul] at hwprod
    exact (pow_ne_zero 2 (mul_ne_zero (mul_ne_zero h2 hu) hr0)) hwprod.symm
  have hwiff : Audit.A1633.quadChar w = 1 ↔ IsSquare w := by
    rw [char_standard]
    exact quadraticChar_one_iff_isSquare hw0
  rw [hwiff]
  constructor
  · rintro ⟨hp, hn⟩
    obtain ⟨x, hx⟩ := ((char_neg_square_criterion K hm _).mp hp).1.exists_sq
    obtain ⟨y, hy⟩ := ((char_neg_square_criterion K hm _).mp hn).1.exists_sq
    have hsum : x ^ 2 + y ^ 2 = 2 * t - 4 * u ^ 2 := by
      linear_combination -hx - hy
    have hdiff : x ^ 2 - y ^ 2 = -2 * u * r := by
      linear_combination -hx + hy
    have hf : (w - (x + y) ^ 2) * (w - (x - y) ^ 2) = 0 := by
      calc
        _ = w ^ 2 - 2 * w * (x ^ 2 + y ^ 2) + (x ^ 2 - y ^ 2) ^ 2 := by ring
        _ = 0 := ?_
      rw [hsum, hdiff]
      dsimp [w]
      linear_combination (4 * t ^ 2) * hs + (4 * u ^ 2) * hr
    rcases mul_eq_zero.mp hf with h | h
    · exact (isSquare_iff_exists_sq _).mpr ⟨x + y, sub_eq_zero.mp h⟩
    · exact (isSquare_iff_exists_sq _).mpr ⟨x - y, sub_eq_zero.mp h⟩
  · intro hw
    obtain ⟨z, hz⟩ := hw.exists_sq
    have hz0 : z ≠ 0 := by
      intro h
      simp [h] at hz
      exact hw0 hz
    have ht : t ≠ 0 := by
      intro ht
      have hneg : Audit.A1633.quadChar w = -1 := by
        apply (char_neg_square_criterion K hm w).mpr
        refine ⟨?_, hw0⟩
        apply (isSquare_iff_exists_sq _).mpr
        refine ⟨2 * u, ?_⟩
        dsimp [w]
        rw [ht]
        ring
      have hone := hwiff.mpr hw
      omega
    have hv (e : K) (he : e = r ∨ e = -r) :
        Audit.A1633.quadChar (2 * u ^ 2 - t + u * e) = -1 := by
      have he2 : e ^ 2 = t ^ 2 - 4 * t + 4 * u ^ 2 := by
        rcases he with h | h <;> simp [h, hr]
      have hv0 : 2 * u ^ 2 - t + u * e ≠ 0 := by
        intro hv
        have hp : (2 * u ^ 2 - t + u * e) * (2 * u ^ 2 - t - u * e) = (s * t) ^ 2 := by
          linear_combination -t ^ 2 * hs - u ^ 2 * he2
        rw [hv, zero_mul] at hp
        exact (pow_ne_zero 2 (mul_ne_zero hs0 ht)) hp.symm
      apply (char_neg_square_criterion K hm _).mpr
      refine ⟨?_, hv0⟩
      apply (isSquare_iff_exists_sq _).mpr
      refine ⟨(w - 2 * u * e) / (2 * z), ?_⟩
      rw [div_pow]
      apply (eq_div_iff (pow_ne_zero 2 (mul_ne_zero h2 hz0))).mpr
      calc
        _ = -4 * w * (2 * u ^ 2 - t + u * e) := by rw [mul_pow, ← hz]; ring
        _ = (w - 2 * u * e) ^ 2 := by
          dsimp [w]
          linear_combination -4 * t ^ 2 * hs - 4 * u ^ 2 * he2
    exact ⟨hv r (Or.inl rfl), by simpa [sub_eq_add_neg] using hv (-r) (Or.inr rfl)⟩

theorem solution : Audit.A1633.claim_13 := by
  classical
  intro K _ _ p n hp hn hcard hmod hsize u a b hU hu hu1 hum1 ha hd s hs
  have hmodK : Fintype.card K % 4 = 3 := by omega
  have hchar : ringChar K ≠ 2 := by
    intro h
    have hEven := FiniteField.even_card_of_char_two h
    omega
  have h2 : (2 : K) ≠ 0 := Ring.two_ne_zero hchar
  have hm : quadraticChar K (-1) = -1 :=
    quadraticChar_neg_one_iff_not_isSquare.mpr (by
      rw [FiniteField.isSquare_neg_one_iff]
      exact not_not.mpr hmodK)
  have hs0 : s ≠ 0 := by
    intro h
    have hu2 : u ^ 2 = 1 := by
      have hh : (0 : K) = 1 - u ^ 2 := by simpa [h] using hs
      linear_combination hh
    rcases sq_eq_one_iff.mp hu2 with h | h
    · exact hu1 h
    · exact hum1 h
  have hd0 : a ^ 2 * b ^ 2 - 4 * a * b + 4 * u ^ 2 ≠ 0 := by
    intro h
    simp [Audit.A1633.quadChar, h] at hd
  have hds : IsSquare (a ^ 2 * b ^ 2 - 4 * a * b + 4 * u ^ 2) := by
    exact (quadraticChar_one_iff_isSquare hd0).mp ((char_standard K _).symm.trans hd)
  obtain ⟨r, hr⟩ := hds.exists_sq
  have hr0 : r ≠ 0 := by
    intro h
    simp [h] at hr
    exact hd0 hr
  have hr' : r ^ 2 = (a * b) ^ 2 - 4 * (a * b) + 4 * u ^ 2 := by
    rw [← hr]
    ring
  constructor
  · intro h
    simp only [mul_assoc] at ⊢
    have hc := (char_algebra_criterion K hm h2 u s (a * b) r hu hs0 hr0 hs hr').mp
      ⟨h r hr.symm, by simpa [sub_eq_add_neg] using h (-r) (by simpa using hr.symm)⟩
    simpa only [mul_assoc] using hc
  · intro h r' hr'
    have hr0' : r' ≠ 0 := by
      intro hz
      exact hd0 (by simpa [hz] using hr'.symm)
    have he : r' ^ 2 = (a * b) ^ 2 - 4 * (a * b) + 4 * u ^ 2 := by
      rw [hr']
      ring
    exact ((char_algebra_criterion K hm h2 u s (a * b) r' hu hs0 hr0' hs he).mpr
      (by simpa only [mul_assoc] using h)).1

end Sub.S2069
