import Mathlib
import Audit.A5816

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9319

open Audit.A5816

-- A5816 p-adic CRT assembly, worker W168
-- Base: W145 crt_galois, kept whole: Hensel chain, finite CRT, Galois ring,
-- finite claim parts. The finite claims and the Hensel chain are both used
-- below, so the whole base stays.
-- Added: W157 p-adic quotient facts, kept in part (unit test, ideal chain).
-- New: p-adic lifts of the mod-p factors, p-adic CRT, prime and primary
-- ideal lists for CycRinf, and the three full claims.

open Polynomial

-- lift of a polynomial over ZMod p to integer coefficients, with degree control
theorem exists_int_lift {p : ℕ} (hp : p ≠ 0) (q : Polynomial (ZMod p)) :
    ∃ a : Polynomial ℤ, a.map (Int.castRingHom (ZMod p)) = q ∧
      a.natDegree ≤ q.natDegree ∧ a.degree ≤ q.degree := by
  haveI : NeZero p := ⟨hp⟩
  set s : Polynomial ℤ :=
    ∑ i ∈ Finset.range (q.natDegree + 1), C ((q.coeff i).val : ℤ) * X ^ i with hs
  have hnat : s.natDegree ≤ q.natDegree := by
    rw [hs]
    apply natDegree_sum_le_of_forall_le
    intro i hi
    apply le_trans (natDegree_C_mul_X_pow_le _ _)
    simp only [Finset.mem_range] at hi
    omega
  have hmap : s.map (Int.castRingHom (ZMod p)) = q := by
    have h1 : (∑ i ∈ Finset.range (q.natDegree + 1), C ((q.coeff i).val : ℤ) * X ^ i).map
        (Int.castRingHom (ZMod p)) =
        ∑ i ∈ Finset.range (q.natDegree + 1), C (q.coeff i) * X ^ i := by
      rw [Polynomial.map_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
        show (Int.castRingHom (ZMod p)) ((q.coeff i).val : ℤ) = q.coeff i from by simp]
    rw [hs, h1, ← as_sum_range_C_mul_X_pow q]
  refine ⟨s, hmap, hnat, ?_⟩
  by_cases hq0 : q = 0
  · have hs0 : s = 0 := by
      rw [hs]
      subst hq0
      simp
    rw [hs0]
    simp
  · rw [degree_eq_natDegree hq0]
    exact le_trans degree_le_natDegree (by exact_mod_cast hnat)

-- bounded Bezout identity over a prime field: the correction terms can be
-- chosen with degree below the degree of the opposite factor
theorem bezout_bounded {p : ℕ} [Fact p.Prime] {g h e : Polynomial (ZMod p)}
    (hg : g ≠ 0) (hh : h ≠ 0) (hcop : IsCoprime g h)
    (he : e.degree < g.degree + h.degree) :
    ∃ a b : Polynomial (ZMod p), a * h + b * g = e ∧ a.degree < g.degree ∧
      b.degree < h.degree := by
  obtain ⟨u, v, huv⟩ := hcop
  set a0 : Polynomial (ZMod p) := e * v with ha0
  set b0 : Polynomial (ZMod p) := e * u with hb0
  set a : Polynomial (ZMod p) := a0 % g with ha
  set q : Polynomial (ZMod p) := a0 / g with hq
  have hdiv : q * g + a = a0 := by
    rw [hq, ha, mul_comm (a0 / g) g]
    exact EuclideanDomain.div_add_mod a0 g
  have hsum : a * h + (b0 + q * h) * g = e := by
    have h1 : a * h + (b0 + q * h) * g = a0 * h + b0 * g := by
      rw [← hdiv]
      ring
    rw [h1, ha0, hb0]
    have h2 : (e * v) * h + (e * u) * g = e * (u * g + v * h) := by ring
    rw [h2, huv, mul_one]
  refine ⟨a, b0 + q * h, hsum, degree_mod_lt a0 hg, ?_⟩
  by_cases hbz : b0 + q * h = 0
  · rw [hbz, degree_zero]
    exact bot_lt_iff_ne_bot.mpr (by simp [hh])
  · have hbg : (b0 + q * h) * g = e - a * h := by
      rw [← hsum]
      ring
    have hdeg1 : ((b0 + q * h) * g).degree < g.degree + h.degree := by
      rw [hbg]
      apply lt_of_le_of_lt (degree_sub_le e (a * h))
      apply max_lt he
      by_cases haz : a = 0
      · rw [haz, zero_mul, degree_zero]
        exact bot_lt_iff_ne_bot.mpr (by simp [hg, hh])
      · have hlt : a.natDegree < g.natDegree := by
          have h2 := degree_mod_lt a0 hg
          rw [degree_eq_natDegree haz, degree_eq_natDegree hg] at h2
          exact WithBot.coe_lt_coe.mp h2
        calc (a * h).degree ≤ ((a.natDegree + h.natDegree : ℕ) : WithBot ℕ) := by
              refine le_trans degree_le_natDegree ?_
              exact_mod_cast natDegree_mul_le
          _ < ((g.natDegree + h.natDegree : ℕ) : WithBot ℕ) := by
              exact_mod_cast Nat.add_lt_add_right hlt h.natDegree
          _ = g.degree + h.degree := by
              rw [degree_eq_natDegree hg, degree_eq_natDegree hh]
              simp
    have hdeg2 : ((b0 + q * h) * g).degree = (b0 + q * h).degree + g.degree :=
      degree_mul
    rw [hdeg2] at hdeg1
    rw [add_comm g.degree h.degree] at hdeg1
    exact lt_of_add_lt_add_right hdeg1

-- vanishing of a bounded Bezout combination: coprime factors force both
-- correction terms to be zero
theorem bezout_eq_zero_of_bounded {p : ℕ} [Fact p.Prime]
    {g h a b : Polynomial (ZMod p)}
    (hg : g ≠ 0) (_hh : h ≠ 0) (hcop : IsCoprime g h)
    (ha : a.degree < g.degree) (_hb : b.degree < h.degree)
    (hsum : a * h + b * g = 0) : a = 0 ∧ b = 0 := by
  have hga : g ∣ a := by
    have h1 : g ∣ a * h := by
      have h2 : a * h = -(b * g) := by linear_combination hsum
      rw [h2]
      exact ⟨-b, by ring⟩
    exact hcop.dvd_of_dvd_mul_right h1
  have ha0 : a = 0 := by
    by_contra hne
    have hle : g.degree ≤ a.degree := degree_le_of_dvd hga hne
    exact absurd (lt_of_lt_of_le ha hle) (lt_irrefl _)
  refine ⟨ha0, ?_⟩
  rw [ha0, zero_mul, zero_add] at hsum
  exact (mul_eq_zero.mp hsum).resolve_right hg

-- two integer polynomials with the same image mod p differ by a multiple
-- of the constant polynomial p
theorem exists_C_mul_of_map_eq {p : ℕ} {f g : Polynomial ℤ}
    (h : f.map (Int.castRingHom (ZMod p)) =
      g.map (Int.castRingHom (ZMod p))) :
    ∃ w : Polynomial ℤ, f - g = C (p : ℤ) * w := by
  obtain ⟨w, hw⟩ := (C_dvd_iff_dvd_coeff (p : ℤ) (f - g)).mpr (fun i => by
    have hi : (((f - g).coeff i : ℤ) : ZMod p) = 0 := by
      have h1 : ((f - g).map (Int.castRingHom (ZMod p))).coeff i = 0 := by
        rw [Polynomial.map_sub, h]
        simp
      rwa [coeff_map] at h1
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd ((f - g).coeff i) p).mp hi)
  exact ⟨w, hw⟩

-- the difference of two monic polynomials of the same degree has degree
-- strictly below that degree
theorem degree_sub_lt_of_monic {f g h : Polynomial ℤ} (hf : f.Monic)
    (hg : g.Monic) (hh : h.Monic)
    (hdeg : f.natDegree = g.natDegree + h.natDegree) :
    (f - g * h).degree < g.degree + h.degree := by
  have hdf : f.degree = ((g.natDegree + h.natDegree : ℕ) : WithBot ℕ) := by
    rw [degree_eq_natDegree hf.ne_zero, hdeg]
  have hdg : (g * h).degree = ((g.natDegree + h.natDegree : ℕ) : WithBot ℕ) := by
    rw [degree_mul, degree_eq_natDegree hg.ne_zero, degree_eq_natDegree hh.ne_zero]
    simp
  have hlc : f.leadingCoeff = (g * h).leadingCoeff := by
    rw [hf.leadingCoeff, (hg.mul hh).leadingCoeff]
  have h1 : (f - g * h).degree < f.degree :=
    degree_sub_lt (by rw [hdf, hdg]) hf.ne_zero hlc
  rw [hdf] at h1
  rw [degree_eq_natDegree hg.ne_zero, degree_eq_natDegree hh.ne_zero]
  simpa using h1

-- a factor that differs from another by a multiple of p has the same
-- image in the residue field
theorem map_eq_of_sub_C_mul {p : ℕ} {g g₀ : Polynomial ℤ} (a : Polynomial ℤ)
    (h : g - g₀ = C (p : ℤ) * a) :
    g.map (Int.castRingHom (ZMod p)) = g₀.map (Int.castRingHom (ZMod p)) := by
  have h2 : g = g₀ + C (p : ℤ) * a := by
    rw [← h]
    ring
  rw [h2, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C]
  simp

-- one Newton step for a coprime factorisation: from a factorisation mod p^k
-- to one mod p^(k+1), with the same degrees, and unique up to p^(k+1)
theorem coprime_lift_step {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k)
    {f g h : Polynomial ℤ}
    (hf : f.Monic) (hg : g.Monic) (hh : h.Monic)
    (hdeg : f.natDegree = g.natDegree + h.natDegree)
    (hcop : IsCoprime (g.map (Int.castRingHom (ZMod p)))
      (h.map (Int.castRingHom (ZMod p))))
    (hfh : ∃ e : Polynomial ℤ, f - g * h = C ((p : ℤ) ^ k) * e) :
    ∃ g' h' : Polynomial ℤ, g'.Monic ∧ h'.Monic ∧
      g'.natDegree = g.natDegree ∧ h'.natDegree = h.natDegree ∧
      (∃ e' : Polynomial ℤ, f - g' * h' = C ((p : ℤ) ^ (k + 1)) * e') ∧
      (∃ a : Polynomial ℤ, g' - g = C ((p : ℤ) ^ k) * a) ∧
      (∃ b : Polynomial ℤ, h' - h = C ((p : ℤ) ^ k) * b) ∧
      ∀ g₁ h₁ : Polynomial ℤ, g₁.Monic → h₁.Monic →
        g₁.natDegree = g.natDegree → h₁.natDegree = h.natDegree →
        (∃ e₁ : Polynomial ℤ, f - g₁ * h₁ = C ((p : ℤ) ^ (k + 1)) * e₁) →
        (∃ a₁ : Polynomial ℤ, g₁ - g = C ((p : ℤ) ^ k) * a₁) →
        (∃ b₁ : Polynomial ℤ, h₁ - h = C ((p : ℤ) ^ k) * b₁) →
        (∃ a₂ : Polynomial ℤ, g₁ - g' = C ((p : ℤ) ^ (k + 1)) * a₂) ∧
        (∃ b₂ : Polynomial ℤ, h₁ - h' = C ((p : ℤ) ^ (k + 1)) * b₂) := by
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨e, he⟩ := hfh
  have hpk0 : ((p : ℤ) ^ k) ≠ 0 := pow_ne_zero k (by exact_mod_cast hp.ne_zero)
  have hmapdeg : ∀ {r : Polynomial ℤ} (hr : r.Monic),
      (r.map (Int.castRingHom (ZMod p))).degree = r.degree := by
    intro r hr
    rw [degree_eq_natDegree (hr.map (Int.castRingHom (ZMod p))).ne_zero,
      hr.natDegree_map (Int.castRingHom (ZMod p)), degree_eq_natDegree hr.ne_zero]
  have hde : (e.map (Int.castRingHom (ZMod p))).degree <
      (g.map (Int.castRingHom (ZMod p))).degree +
        (h.map (Int.castRingHom (ZMod p))).degree := by
    have hlt := degree_sub_lt_of_monic hf hg hh hdeg
    rw [he, degree_C_mul hpk0] at hlt
    rw [hmapdeg hg, hmapdeg hh]
    exact lt_of_le_of_lt degree_map_le hlt
  obtain ⟨a0, b0, hab0, ha0deg, hb0deg⟩ := bezout_bounded
    (hg.map (Int.castRingHom (ZMod p))).ne_zero
    (hh.map (Int.castRingHom (ZMod p))).ne_zero hcop hde
  obtain ⟨a, hamap, _, hadeg⟩ := exists_int_lift hp.ne_zero a0
  obtain ⟨b, hbmap, _, hbdeg⟩ := exists_int_lift hp.ne_zero b0
  have hadeg' : a.degree < g.degree := by
    apply lt_of_le_of_lt hadeg
    rw [← hmapdeg hg]
    exact ha0deg
  have hbdeg' : b.degree < h.degree := by
    apply lt_of_le_of_lt hbdeg
    rw [← hmapdeg hh]
    exact hb0deg
  have hCgdeg : (C ((p : ℤ) ^ k) * a).degree < g.degree := by
    rw [degree_C_mul hpk0]
    exact hadeg'
  have hChdeg : (C ((p : ℤ) ^ k) * b).degree < h.degree := by
    rw [degree_C_mul hpk0]
    exact hbdeg'
  set g' : Polynomial ℤ := g + C ((p : ℤ) ^ k) * a with hg'
  set h' : Polynomial ℤ := h + C ((p : ℤ) ^ k) * b with hh'
  have hg'mon : g'.Monic := hg.add_of_left hCgdeg
  have hh'mon : h'.Monic := hh.add_of_left hChdeg
  have hg'nat : g'.natDegree = g.natDegree :=
    natDegree_add_eq_left_of_degree_lt hCgdeg
  have hh'nat : h'.natDegree = h.natDegree :=
    natDegree_add_eq_left_of_degree_lt hChdeg
  obtain ⟨w, hw⟩ := exists_C_mul_of_map_eq (p := p)
    (f := a * h + b * g) (g := e) (by
      rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, hamap, hbmap]
      exact hab0)
  have hCpow : ∀ m n : ℕ, C ((p : ℤ) ^ m) * C ((p : ℤ) ^ n) =
      C ((p : ℤ) ^ (m + n)) := by
    intro m n
    rw [← C_mul, ← pow_add]
  have hC1 : C ((p : ℤ) ^ k) * C (p : ℤ) = C ((p : ℤ) ^ (k + 1)) := by
    rw [← hCpow k 1, pow_one]
  have hC2 : C ((p : ℤ) ^ (2 * k)) =
      C ((p : ℤ) ^ (k + 1)) * C ((p : ℤ) ^ (k - 1)) := by
    have h2k : (k + 1) + (k - 1) = 2 * k := by omega
    rw [← h2k]
    exact (hCpow (k + 1) (k - 1)).symm
  have hprod : g' * h' = g * h + C ((p : ℤ) ^ k) * (a * h + b * g) +
      C ((p : ℤ) ^ (2 * k)) * (a * b) := by
    rw [hg', hh']
    have hC : C ((p : ℤ) ^ k) * C ((p : ℤ) ^ k) = C ((p : ℤ) ^ (2 * k)) := by
      rw [show 2 * k = k + k by ring]
      exact hCpow k k
    calc (g + C ((p : ℤ) ^ k) * a) * (h + C ((p : ℤ) ^ k) * b)
        = g * h + C ((p : ℤ) ^ k) * (a * h + b * g) +
          (C ((p : ℤ) ^ k) * C ((p : ℤ) ^ k)) * (a * b) := by ring
      _ = g * h + C ((p : ℤ) ^ k) * (a * h + b * g) +
          C ((p : ℤ) ^ (2 * k)) * (a * b) := by rw [hC]
  have hab2 : a * h + b * g = e + C (p : ℤ) * w := by
    linear_combination hw
  have hdiv : f - g' * h' =
      C ((p : ℤ) ^ (k + 1)) * (-w - C ((p : ℤ) ^ (k - 1)) * (a * b)) := by
    have hsub : f - g' * h' = (f - g * h) - C ((p : ℤ) ^ k) * (a * h + b * g) -
        C ((p : ℤ) ^ (2 * k)) * (a * b) := by
      rw [hprod]
      ring
    rw [hsub, he, hab2, hC2]
    have key : C ((p : ℤ) ^ k) * (C (p : ℤ) * w) =
        C ((p : ℤ) ^ (k + 1)) * w := by
      rw [← mul_assoc, hC1]
    calc C ((p : ℤ) ^ k) * e - C ((p : ℤ) ^ k) * (e + C (p : ℤ) * w) -
          (C ((p : ℤ) ^ (k + 1)) * C ((p : ℤ) ^ (k - 1))) * (a * b)
        = C ((p : ℤ) ^ k) * e - (C ((p : ℤ) ^ k) * e + C ((p : ℤ) ^ k) * (C (p : ℤ) * w)) -
          (C ((p : ℤ) ^ (k + 1)) * C ((p : ℤ) ^ (k - 1))) * (a * b) := by rw [mul_add]
      _ = -(C ((p : ℤ) ^ (k + 1)) * w) -
          C ((p : ℤ) ^ (k + 1)) * (C ((p : ℤ) ^ (k - 1)) * (a * b)) := by rw [key]; ring
      _ = C ((p : ℤ) ^ (k + 1)) * (-w -
          C ((p : ℤ) ^ (k - 1)) * (a * b)) := by ring
  refine ⟨g', h', hg'mon, hh'mon, hg'nat, hh'nat, ⟨_, hdiv⟩, ⟨a, by rw [hg']; ring⟩,
    ⟨b, by rw [hh']; ring⟩, ?_⟩
  intro g₁ h₁ hg₁mon hh₁mon hg₁nat hh₁nat ⟨e₁, he₁⟩ ⟨a₁, ha₁⟩ ⟨b₁, hb₁⟩
  have hdegdiffg : (g₁ - g).degree < g.degree := by
    have h1 : (g₁ - g).degree < g₁.degree := by
      apply degree_sub_lt_left
      · rw [degree_eq_natDegree hg₁mon.ne_zero, degree_eq_natDegree hg.ne_zero, hg₁nat]
      · exact hg₁mon.ne_zero
      · rw [hg₁mon.leadingCoeff, hg.leadingCoeff]
    rwa [show g₁.degree = g.degree from by
      rw [degree_eq_natDegree hg₁mon.ne_zero, degree_eq_natDegree hg.ne_zero, hg₁nat]] at h1
  have hdegdiffh : (h₁ - h).degree < h.degree := by
    have h1 : (h₁ - h).degree < h₁.degree := by
      apply degree_sub_lt_left
      · rw [degree_eq_natDegree hh₁mon.ne_zero, degree_eq_natDegree hh.ne_zero, hh₁nat]
      · exact hh₁mon.ne_zero
      · rw [hh₁mon.leadingCoeff, hh.leadingCoeff]
    rwa [show h₁.degree = h.degree from by
      rw [degree_eq_natDegree hh₁mon.ne_zero, degree_eq_natDegree hh.ne_zero, hh₁nat]] at h1
  have ha₁deg : a₁.degree < g.degree := by
    have h4 := congrArg Polynomial.degree ha₁
    rw [degree_C_mul hpk0] at h4
    rw [← h4]
    exact hdegdiffg
  have hb₁deg : b₁.degree < h.degree := by
    have h4 := congrArg Polynomial.degree hb₁
    rw [degree_C_mul hpk0] at h4
    rw [← h4]
    exact hdegdiffh
  have hprod₁ : g₁ * h₁ = g * h + C ((p : ℤ) ^ k) * (a₁ * h + b₁ * g) +
      C ((p : ℤ) ^ (2 * k)) * (a₁ * b₁) := by
    have e1 : g₁ = g + C ((p : ℤ) ^ k) * a₁ := by
      rw [← ha₁]
      ring
    have e2 : h₁ = h + C ((p : ℤ) ^ k) * b₁ := by
      rw [← hb₁]
      ring
    rw [e1, e2]
    have hC : C ((p : ℤ) ^ k) * C ((p : ℤ) ^ k) = C ((p : ℤ) ^ (2 * k)) := by
      rw [show 2 * k = k + k by ring]
      exact hCpow k k
    calc (g + C ((p : ℤ) ^ k) * a₁) * (h + C ((p : ℤ) ^ k) * b₁)
        = g * h + C ((p : ℤ) ^ k) * (a₁ * h + b₁ * g) +
          (C ((p : ℤ) ^ k) * C ((p : ℤ) ^ k)) * (a₁ * b₁) := by ring
      _ = g * h + C ((p : ℤ) ^ k) * (a₁ * h + b₁ * g) +
          C ((p : ℤ) ^ (2 * k)) * (a₁ * b₁) := by rw [hC]
  have hkey : C ((p : ℤ) ^ k) * ((a₁ * h + b₁ * g) - e) =
      C ((p : ℤ) ^ (k + 1)) * (-e₁ - C ((p : ℤ) ^ (k - 1)) * (a₁ * b₁)) := by
    have hsub₁ : f - g₁ * h₁ = (f - g * h) - C ((p : ℤ) ^ k) * (a₁ * h + b₁ * g) -
        C ((p : ℤ) ^ (2 * k)) * (a₁ * b₁) := by
      rw [hprod₁]
      ring
    rw [he₁, he] at hsub₁
    have hC2' : C ((p : ℤ) ^ (k + 1)) * C ((p : ℤ) ^ (k - 1)) =
        C ((p : ℤ) ^ (2 * k)) := by
      have h2k : (k + 1) + (k - 1) = 2 * k := by omega
      rw [← h2k]
      exact hCpow (k + 1) (k - 1)
    linear_combination hsub₁ + (a₁ * b₁) * hC2'
  obtain ⟨w₁, hw₁⟩ : ∃ w₁ : Polynomial ℤ, (a₁ * h + b₁ * g) - e =
      C (p : ℤ) * w₁ := by
    have hCpk_ne : C ((p : ℤ) ^ k) ≠ 0 := C_ne_zero.mpr hpk0
    have h2 : C ((p : ℤ) ^ k) * (C (p : ℤ) *
        (-e₁ - C ((p : ℤ) ^ (k - 1)) * (a₁ * b₁))) =
        C ((p : ℤ) ^ (k + 1)) * (-e₁ - C ((p : ℤ) ^ (k - 1)) * (a₁ * b₁)) := by
      rw [← mul_assoc, hC1]
    have h3 : C ((p : ℤ) ^ k) * ((a₁ * h + b₁ * g) - e) =
        C ((p : ℤ) ^ k) * (C (p : ℤ) *
          (-e₁ - C ((p : ℤ) ^ (k - 1)) * (a₁ * b₁))) := by
      rw [hkey, h2]
    exact ⟨-e₁ - C ((p : ℤ) ^ (k - 1)) * (a₁ * b₁), mul_left_cancel₀ hCpk_ne h3⟩
  have hm1 : (a₁.map (Int.castRingHom (ZMod p))) * (h.map (Int.castRingHom (ZMod p))) +
      (b₁.map (Int.castRingHom (ZMod p))) * (g.map (Int.castRingHom (ZMod p))) =
      e.map (Int.castRingHom (ZMod p)) := by
    have hmap : ((a₁ * h + b₁ * g) - e).map (Int.castRingHom (ZMod p)) = 0 := by
      rw [hw₁, Polynomial.map_mul, Polynomial.map_C]
      simp
    rw [Polynomial.map_sub, sub_eq_zero, Polynomial.map_add, Polynomial.map_mul,
      Polynomial.map_mul] at hmap
    exact hmap
  have hm0 : (a.map (Int.castRingHom (ZMod p))) * (h.map (Int.castRingHom (ZMod p))) +
      (b.map (Int.castRingHom (ZMod p))) * (g.map (Int.castRingHom (ZMod p))) =
      e.map (Int.castRingHom (ZMod p)) := by
    rw [hamap, hbmap]
    exact hab0
  have hdiff : ((a₁.map (Int.castRingHom (ZMod p))) - (a.map (Int.castRingHom (ZMod p)))) *
        (h.map (Int.castRingHom (ZMod p))) +
        ((b₁.map (Int.castRingHom (ZMod p))) - (b.map (Int.castRingHom (ZMod p)))) *
        (g.map (Int.castRingHom (ZMod p))) = 0 := by
    linear_combination hm1 - hm0
  have hma₁ : (a₁.map (Int.castRingHom (ZMod p))).degree <
      (g.map (Int.castRingHom (ZMod p))).degree := by
    rw [hmapdeg hg]
    exact lt_of_le_of_lt degree_map_le ha₁deg
  have hma : (a.map (Int.castRingHom (ZMod p))).degree <
      (g.map (Int.castRingHom (ZMod p))).degree := by
    rw [hmapdeg hg]
    exact lt_of_le_of_lt degree_map_le hadeg'
  have hmb₁ : (b₁.map (Int.castRingHom (ZMod p))).degree <
      (h.map (Int.castRingHom (ZMod p))).degree := by
    rw [hmapdeg hh]
    exact lt_of_le_of_lt degree_map_le hb₁deg
  have hmb : (b.map (Int.castRingHom (ZMod p))).degree <
      (h.map (Int.castRingHom (ZMod p))).degree := by
    rw [hmapdeg hh]
    exact lt_of_le_of_lt degree_map_le hbdeg'
  have hd1 : ((a₁.map (Int.castRingHom (ZMod p))) -
      (a.map (Int.castRingHom (ZMod p)))).degree <
      (g.map (Int.castRingHom (ZMod p))).degree := by
    apply lt_of_le_of_lt (degree_sub_le _ _)
    exact max_lt hma₁ hma
  have hd2 : ((b₁.map (Int.castRingHom (ZMod p))) -
      (b.map (Int.castRingHom (ZMod p)))).degree <
      (h.map (Int.castRingHom (ZMod p))).degree := by
    apply lt_of_le_of_lt (degree_sub_le _ _)
    exact max_lt hmb₁ hmb
  obtain ⟨hza, hzb⟩ := bezout_eq_zero_of_bounded
    (hg.map (Int.castRingHom (ZMod p))).ne_zero
    (hh.map (Int.castRingHom (ZMod p))).ne_zero hcop hd1 hd2 hdiff
  have hmapa : a₁.map (Int.castRingHom (ZMod p)) =
      a.map (Int.castRingHom (ZMod p)) := sub_eq_zero.mp hza
  have hmapb : b₁.map (Int.castRingHom (ZMod p)) =
      b.map (Int.castRingHom (ZMod p)) := sub_eq_zero.mp hzb
  obtain ⟨u₁, hu₁⟩ := exists_C_mul_of_map_eq (p := p) (f := a₁) (g := a) hmapa
  obtain ⟨v₁, hv₁⟩ := exists_C_mul_of_map_eq (p := p) (f := b₁) (g := b) hmapb
  refine ⟨⟨u₁, ?_⟩, ⟨v₁, ?_⟩⟩
  · have e1 : g₁ - g' = C ((p : ℤ) ^ k) * (a₁ - a) := by
      have e1a : g₁ = g + C ((p : ℤ) ^ k) * a₁ := by
        rw [← ha₁]
        ring
      rw [e1a, hg']
      ring
    rw [e1, hu₁, ← mul_assoc, hC1]
  · have e1 : h₁ - h' = C ((p : ℤ) ^ k) * (b₁ - b) := by
      have e1b : h₁ = h + C ((p : ℤ) ^ k) * b₁ := by
        rw [← hb₁]
        ring
      rw [e1b, hh']
      ring
    rw [e1, hv₁, ← mul_assoc, hC1]

-- iteration of the Newton step: a coprime factorisation mod p lifts to
-- every level p^k, uniquely at each level
theorem coprime_lift {p : ℕ} (hp : p.Prime) {f g₀ h₀ : Polynomial ℤ}
    (hf : f.Monic) (hg₀ : g₀.Monic) (hh₀ : h₀.Monic)
    (hdeg : f.natDegree = g₀.natDegree + h₀.natDegree)
    (hcop : IsCoprime (g₀.map (Int.castRingHom (ZMod p)))
      (h₀.map (Int.castRingHom (ZMod p))))
    (hfh : ∃ e : Polynomial ℤ, f - g₀ * h₀ = C (p : ℤ) * e) :
    ∀ k : ℕ, 1 ≤ k → ∃ g h : Polynomial ℤ, g.Monic ∧ h.Monic ∧
      g.natDegree = g₀.natDegree ∧ h.natDegree = h₀.natDegree ∧
      (∃ e : Polynomial ℤ, f - g * h = C ((p : ℤ) ^ k) * e) ∧
      (∃ a : Polynomial ℤ, g - g₀ = C (p : ℤ) * a) ∧
      (∃ b : Polynomial ℤ, h - h₀ = C (p : ℤ) * b) ∧
      ∀ g₁ h₁ : Polynomial ℤ, g₁.Monic → h₁.Monic →
        g₁.natDegree = g₀.natDegree → h₁.natDegree = h₀.natDegree →
        (∃ e₁ : Polynomial ℤ, f - g₁ * h₁ = C ((p : ℤ) ^ k) * e₁) →
        (∃ a₁ : Polynomial ℤ, g₁ - g₀ = C (p : ℤ) * a₁) →
        (∃ b₁ : Polynomial ℤ, h₁ - h₀ = C (p : ℤ) * b₁) →
        (∃ a₂ : Polynomial ℤ, g₁ - g = C ((p : ℤ) ^ k) * a₂) ∧
        (∃ b₂ : Polynomial ℤ, h₁ - h = C ((p : ℤ) ^ k) * b₂) := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base =>
    refine ⟨g₀, h₀, hg₀, hh₀, rfl, rfl, ?_, ⟨0, by simp⟩, ⟨0, by simp⟩, ?_⟩
    · obtain ⟨e, he⟩ := hfh
      exact ⟨e, by rw [pow_one]; exact he⟩
    · intro g₁ h₁ hg₁ hh₁ hg₁nat hh₁nat ⟨e₁, he₁⟩ ⟨a₁, ha₁⟩ ⟨b₁, hb₁⟩
      exact ⟨⟨a₁, by rw [pow_one]; exact ha₁⟩, ⟨b₁, by rw [pow_one]; exact hb₁⟩⟩
  | succ k hk ih =>
    obtain ⟨g, h, hgmon, hhmon, hgnat, hhnat, ⟨e, he⟩, ⟨ag, hag⟩, ⟨bh, hbh⟩,
      huniq⟩ := ih
    have hmapg : g.map (Int.castRingHom (ZMod p)) =
        g₀.map (Int.castRingHom (ZMod p)) := map_eq_of_sub_C_mul ag hag
    have hmaph : h.map (Int.castRingHom (ZMod p)) =
        h₀.map (Int.castRingHom (ZMod p)) := map_eq_of_sub_C_mul bh hbh
    have hcop' : IsCoprime (g.map (Int.castRingHom (ZMod p)))
        (h.map (Int.castRingHom (ZMod p))) := by
      rw [hmapg, hmaph]
      exact hcop
    have hdeg' : f.natDegree = g.natDegree + h.natDegree := by
      rw [hgnat, hhnat]
      exact hdeg
    obtain ⟨g', h', hg'mon, hh'mon, hg'nat, hh'nat, ⟨e', he'⟩, ⟨ag', hag'⟩,
      ⟨bh', hbh'⟩, huniq'⟩ :=
      coprime_lift_step hp hk hf hgmon hhmon hdeg' hcop' ⟨e, he⟩
    have hga : ∃ a : Polynomial ℤ, g' - g₀ = C (p : ℤ) * a := by
      refine ⟨C ((p : ℤ) ^ (k - 1)) * ag' + ag, ?_⟩
      have e1 : g' - g₀ = (g' - g) + (g - g₀) := by ring
      rw [e1, hag', hag]
      have hpk : C ((p : ℤ) ^ k) = C (p : ℤ) * C ((p : ℤ) ^ (k - 1)) := by
        have hkk : k = (k - 1) + 1 := by omega
        conv_lhs => rw [hkk, pow_succ]
        rw [C_mul, mul_comm]
      rw [hpk]
      ring
    have hgb : ∃ b : Polynomial ℤ, h' - h₀ = C (p : ℤ) * b := by
      refine ⟨C ((p : ℤ) ^ (k - 1)) * bh' + bh, ?_⟩
      have e1 : h' - h₀ = (h' - h) + (h - h₀) := by ring
      rw [e1, hbh', hbh]
      have hpk : C ((p : ℤ) ^ k) = C (p : ℤ) * C ((p : ℤ) ^ (k - 1)) := by
        have hkk : k = (k - 1) + 1 := by omega
        conv_lhs => rw [hkk, pow_succ]
        rw [C_mul, mul_comm]
      rw [hpk]
      ring
    refine ⟨g', h', hg'mon, hh'mon, by rw [hg'nat, hgnat], by rw [hh'nat, hhnat],
      ⟨e', he'⟩, hga, hgb, ?_⟩
    · intro g₁ h₁ hg₁mon hh₁mon hg₁nat hh₁nat ⟨e₁, he₁⟩ ⟨a₁, ha₁⟩ ⟨b₁, hb₁⟩
      obtain ⟨⟨a₂, ha₂⟩, ⟨b₂, hb₂⟩⟩ := huniq g₁ h₁ hg₁mon hh₁mon hg₁nat hh₁nat
        ⟨C (p : ℤ) * e₁, by
          rw [he₁]
          have hC : C ((p : ℤ) ^ (k + 1)) = C ((p : ℤ) ^ k) * C (p : ℤ) := by
            rw [← C_mul, pow_succ]
          rw [hC]
          ring⟩ ⟨a₁, ha₁⟩ ⟨b₁, hb₁⟩
      exact huniq' g₁ h₁ hg₁mon hh₁mon (by rw [hg₁nat, ← hgnat])
        (by rw [hh₁nat, ← hhnat]) ⟨e₁, he₁⟩ ⟨a₂, ha₂⟩ ⟨b₂, hb₂⟩
open Filter Topology

-- W140 additions, built on W135 coprime_lift above
-- reduction map from p-adic integers to the residue field
noncomputable def padicRed {p : ℕ} [Fact p.Prime] : PadicInt p →+* ZMod p :=
  (ZMod.castHom (show p ∣ p ^ 1 from ⟨1, by simp⟩) (ZMod p)).comp (PadicInt.toZModPow 1)

-- a monic integer polynomial whose reduction mod p is irreducible is irreducible
theorem monic_irreducible_of_irreducible_map_mod {p : ℕ} [Fact p.Prime]
    {g : Polynomial ℤ} (hg : g.Monic)
    (hirr : Irreducible (g.map (Int.castRingHom (ZMod p)))) :
    Irreducible g :=
  Monic.irreducible_of_irreducible_map (Int.castRingHom (ZMod p)) g hg hirr

-- the lifted factor in coprime_lift stays irreducible at every level
theorem coprime_lift_irreducible {p : ℕ} (hp : p.Prime) {f g₀ h₀ : Polynomial ℤ}
    (hf : f.Monic) (hg₀ : g₀.Monic) (hh₀ : h₀.Monic)
    (hdeg : f.natDegree = g₀.natDegree + h₀.natDegree)
    (hcop : IsCoprime (g₀.map (Int.castRingHom (ZMod p)))
      (h₀.map (Int.castRingHom (ZMod p))))
    (hfh : ∃ e : Polynomial ℤ, f - g₀ * h₀ = C (p : ℤ) * e)
    (hirr : Irreducible (g₀.map (Int.castRingHom (ZMod p)))) :
    ∀ k : ℕ, 1 ≤ k → ∃ g h : Polynomial ℤ, g.Monic ∧ h.Monic ∧
      g.natDegree = g₀.natDegree ∧ h.natDegree = h₀.natDegree ∧
      (∃ e : Polynomial ℤ, f - g * h = C ((p : ℤ) ^ k) * e) ∧
      (∃ a : Polynomial ℤ, g - g₀ = C (p : ℤ) * a) ∧
      (∃ b : Polynomial ℤ, h - h₀ = C (p : ℤ) * b) ∧ Irreducible g ∧
      ∀ g₁ h₁ : Polynomial ℤ, g₁.Monic → h₁.Monic →
        g₁.natDegree = g₀.natDegree → h₁.natDegree = h₀.natDegree →
        (∃ e₁ : Polynomial ℤ, f - g₁ * h₁ = C ((p : ℤ) ^ k) * e₁) →
        (∃ a₁ : Polynomial ℤ, g₁ - g₀ = C (p : ℤ) * a₁) →
        (∃ b₁ : Polynomial ℤ, h₁ - h₀ = C (p : ℤ) * b₁) →
        (∃ a₂ : Polynomial ℤ, g₁ - g = C ((p : ℤ) ^ k) * a₂) ∧
        (∃ b₂ : Polynomial ℤ, h₁ - h = C ((p : ℤ) ^ k) * b₂) := by
  intro k hk
  haveI : Fact p.Prime := ⟨hp⟩
  obtain ⟨g, h, hgmon, hhmon, hgnat, hhnat, hdiv, ⟨a, ha⟩, hb, huniq⟩ :=
    coprime_lift hp hf hg₀ hh₀ hdeg hcop hfh k hk
  have hmap : g.map (Int.castRingHom (ZMod p)) =
      g₀.map (Int.castRingHom (ZMod p)) := map_eq_of_sub_C_mul a ha
  have hirrG : Irreducible g :=
    monic_irreducible_of_irreducible_map_mod (p := p) hgmon (by rw [hmap]; exact hirr)
  exact ⟨g, h, hgmon, hhmon, hgnat, hhnat, hdiv, ⟨a, ha⟩, hb, hirrG, huniq⟩

-- telescoping: a compatible family differs by a multiple of p^n from level n on
theorem compat_sub_dvd {p : ℕ} {G : ℕ → Polynomial ℤ}
    (hcompat : ∀ k, 1 ≤ k → ∃ a, G (k + 1) - G k = C ((p : ℤ) ^ k) * a) :
    ∀ {n m : ℕ}, 1 ≤ n → n ≤ m → ∃ c, G m - G n = C ((p : ℤ) ^ n) * c := by
  intro n m hn hnm
  induction m, hnm using Nat.le_induction with
  | base => exact ⟨0, by simp⟩
  | succ m hnm ih =>
    obtain ⟨c, hc⟩ := ih
    obtain ⟨a, ha⟩ := hcompat m (by omega)
    refine ⟨C ((p : ℤ) ^ (m - n)) * a + c, ?_⟩
    have e1 : G (m + 1) - G n = (G (m + 1) - G m) + (G m - G n) := by ring
    rw [e1, ha, hc]
    have hpow : C ((p : ℤ) ^ m) = C ((p : ℤ) ^ n) * C ((p : ℤ) ^ (m - n)) := by
      rw [← C_mul, ← pow_add, Nat.add_sub_cancel' hnm]
    rw [hpow]
    ring

-- the lifted factors form a compatible family, level by level
theorem coprime_lift_compat_family {p : ℕ} (hp : p.Prime) {f g₀ h₀ : Polynomial ℤ}
    (hf : f.Monic) (hg₀ : g₀.Monic) (hh₀ : h₀.Monic)
    (hdeg : f.natDegree = g₀.natDegree + h₀.natDegree)
    (hcop : IsCoprime (g₀.map (Int.castRingHom (ZMod p)))
      (h₀.map (Int.castRingHom (ZMod p))))
    (hfh : ∃ e : Polynomial ℤ, f - g₀ * h₀ = C (p : ℤ) * e)
    (hirr : Irreducible (g₀.map (Int.castRingHom (ZMod p)))) :
    ∃ G H : ℕ → Polynomial ℤ,
      (∀ k, 1 ≤ k → (G k).Monic ∧ (H k).Monic ∧ (G k).natDegree = g₀.natDegree ∧
        (H k).natDegree = h₀.natDegree ∧ (∃ e, f - G k * H k = C ((p : ℤ) ^ k) * e) ∧
        (∃ a, G k - g₀ = C (p : ℤ) * a) ∧ (∃ b, H k - h₀ = C (p : ℤ) * b) ∧
        Irreducible (G k) ∧
        ∀ g₁ h₁ : Polynomial ℤ, g₁.Monic → h₁.Monic →
          g₁.natDegree = g₀.natDegree → h₁.natDegree = h₀.natDegree →
          (∃ e₁ : Polynomial ℤ, f - g₁ * h₁ = C ((p : ℤ) ^ k) * e₁) →
          (∃ a₁ : Polynomial ℤ, g₁ - g₀ = C (p : ℤ) * a₁) →
          (∃ b₁ : Polynomial ℤ, h₁ - h₀ = C (p : ℤ) * b₁) →
          (∃ a₂ : Polynomial ℤ, g₁ - G k = C ((p : ℤ) ^ k) * a₂) ∧
          (∃ b₂ : Polynomial ℤ, h₁ - H k = C ((p : ℤ) ^ k) * b₂)) ∧
      (∀ k, 1 ≤ k → ∃ a, G (k + 1) - G k = C ((p : ℤ) ^ k) * a) ∧
      (∀ k, 1 ≤ k → ∃ b, H (k + 1) - H k = C ((p : ℤ) ^ k) * b) := by
  have key : ∀ k : ℕ, ∃ g h : Polynomial ℤ, 1 ≤ k →
      (g.Monic ∧ h.Monic ∧ g.natDegree = g₀.natDegree ∧ h.natDegree = h₀.natDegree ∧
        (∃ e, f - g * h = C ((p : ℤ) ^ k) * e) ∧
        (∃ a, g - g₀ = C (p : ℤ) * a) ∧ (∃ b, h - h₀ = C (p : ℤ) * b) ∧
        Irreducible g ∧
        ∀ g₁ h₁ : Polynomial ℤ, g₁.Monic → h₁.Monic →
          g₁.natDegree = g₀.natDegree → h₁.natDegree = h₀.natDegree →
          (∃ e₁ : Polynomial ℤ, f - g₁ * h₁ = C ((p : ℤ) ^ k) * e₁) →
          (∃ a₁ : Polynomial ℤ, g₁ - g₀ = C (p : ℤ) * a₁) →
          (∃ b₁ : Polynomial ℤ, h₁ - h₀ = C (p : ℤ) * b₁) →
          (∃ a₂ : Polynomial ℤ, g₁ - g = C ((p : ℤ) ^ k) * a₂) ∧
          (∃ b₂ : Polynomial ℤ, h₁ - h = C ((p : ℤ) ^ k) * b₂)) := by
    intro k
    by_cases hk : 1 ≤ k
    · obtain ⟨g, h, hg, hh, hgn, hhn, hdiv, hga, hgb, hirrG, huniq⟩ :=
        coprime_lift_irreducible hp hf hg₀ hh₀ hdeg hcop hfh hirr k hk
      exact ⟨g, h, fun _ => ⟨hg, hh, hgn, hhn, hdiv, hga, hgb, hirrG, huniq⟩⟩
    · exact ⟨g₀, h₀, fun h => absurd h hk⟩
  choose G H hGH using key
  refine ⟨G, H, hGH, ?_, ?_⟩
  · intro k hk
    obtain ⟨hgmon, hhmon, hgnat, hhnat, hdiv, hga, hgb, hirrG, huniq⟩ := hGH k hk
    obtain ⟨hgmon1, hhmon1, hgnat1, hhnat1, hdiv1, hga1, hgb1, _hirr1, _huniq1⟩ :=
      hGH (k + 1) (by omega)
    obtain ⟨e1, he1⟩ := hdiv1
    have hdiv1k : ∃ e, f - G (k + 1) * H (k + 1) = C ((p : ℤ) ^ k) * e := by
      refine ⟨C (p : ℤ) * e1, ?_⟩
      rw [he1]
      have hC : C ((p : ℤ) ^ (k + 1)) = C ((p : ℤ) ^ k) * C (p : ℤ) := by
        rw [← C_mul, pow_succ]
      rw [hC]
      ring
    obtain ⟨⟨a2, ha2⟩, ⟨_b2, _hb2⟩⟩ :=
      huniq (G (k + 1)) (H (k + 1)) hgmon1 hhmon1 hgnat1 hhnat1 hdiv1k hga1 hgb1
    exact ⟨a2, ha2⟩
  · intro k hk
    obtain ⟨hgmon, hhmon, hgnat, hhnat, hdiv, hga, hgb, hirrG, huniq⟩ := hGH k hk
    obtain ⟨hgmon1, hhmon1, hgnat1, hhnat1, hdiv1, hga1, hgb1, _hirr1, _huniq1⟩ :=
      hGH (k + 1) (by omega)
    obtain ⟨e1, he1⟩ := hdiv1
    have hdiv1k : ∃ e, f - G (k + 1) * H (k + 1) = C ((p : ℤ) ^ k) * e := by
      refine ⟨C (p : ℤ) * e1, ?_⟩
      rw [he1]
      have hC : C ((p : ℤ) ^ (k + 1)) = C ((p : ℤ) ^ k) * C (p : ℤ) := by
        rw [← C_mul, pow_succ]
      rw [hC]
      ring
    obtain ⟨⟨_a2, _ha2⟩, ⟨b2, hb2⟩⟩ :=
      huniq (G (k + 1)) (H (k + 1)) hgmon1 hhmon1 hgnat1 hhnat1 hdiv1k hga1 hgb1
    exact ⟨b2, hb2⟩

-- coefficients of a compatible family form a Cauchy sequence in the p-adic integers
theorem coeff_cauchy_of_compat {p : ℕ} [Fact p.Prime] {G : ℕ → Polynomial ℤ}
    (hcompat : ∀ k, 1 ≤ k → ∃ a, G (k + 1) - G k = C ((p : ℤ) ^ k) * a)
    (i : ℕ) : CauchySeq (fun n => ((G n).coeff i : PadicInt p)) := by
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hpow_tendsto : Tendsto (fun n : ℕ => (p : ℝ) ^ (-(n : ℤ))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => ((p : ℝ)⁻¹) ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr (Nat.cast_nonneg p))
        (inv_lt_one_of_one_lt₀ hp1)
    have h2 : (fun n : ℕ => (p : ℝ) ^ (-(n : ℤ))) = (fun n : ℕ => ((p : ℝ)⁻¹) ^ n) := by
      funext n
      rw [zpow_neg, zpow_natCast, inv_pow]
    rw [h2]
    exact h1
  have hbound1 : ∀ {m n N : ℕ}, 1 ≤ N → N ≤ n → n ≤ m →
      ‖((G m).coeff i : PadicInt p) - ((G n).coeff i : PadicInt p)‖ ≤
        (p : ℝ) ^ (-(N : ℤ)) := by
    intro m n N hN1 hNn hnm
    obtain ⟨c, hc⟩ := compat_sub_dvd hcompat (le_trans hN1 hNn) hnm
    have hcoeff : (p : ℤ) ^ N ∣ (G m).coeff i - (G n).coeff i := by
      have h1 : (G m).coeff i - (G n).coeff i = (p : ℤ) ^ n * c.coeff i := by
        rw [← coeff_sub, hc, coeff_C_mul]
      rw [h1]
      exact (pow_dvd_pow (p : ℤ) hNn).trans (dvd_mul_right _ _)
    have hcast : ((G m).coeff i : PadicInt p) - ((G n).coeff i : PadicInt p) =
        (((G m).coeff i - (G n).coeff i : ℤ) : PadicInt p) := by rw [Int.cast_sub]
    rw [hcast]
    exact (PadicInt.norm_int_le_pow_iff_dvd).mpr hcoeff
  have hbound : ∀ {m n N : ℕ}, 1 ≤ N → N ≤ n → N ≤ m →
      ‖((G m).coeff i : PadicInt p) - ((G n).coeff i : PadicInt p)‖ ≤
        (p : ℝ) ^ (-(N : ℤ)) := by
    intro m n N hN1 hNn hNm
    rcases le_total n m with hnm | hmn
    · exact hbound1 hN1 hNn hnm
    · rw [norm_sub_rev]
      exact hbound1 hN1 hNm hmn
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨N₀, hN₀⟩ :=
    Filter.eventually_atTop.mp (hpow_tendsto.eventually (Iio_mem_nhds hε))
  refine ⟨max N₀ 1, fun m hm n hn => ?_⟩
  have hN1 : 1 ≤ max N₀ 1 := le_max_right _ _
  have hNm : max N₀ 1 ≤ m := hm
  have hNn : max N₀ 1 ≤ n := hn
  calc dist ((G m).coeff i : PadicInt p) ((G n).coeff i : PadicInt p)
      = ‖((G m).coeff i : PadicInt p) - ((G n).coeff i : PadicInt p)‖ :=
        dist_eq_norm _ _
    _ ≤ (p : ℝ) ^ (-((max N₀ 1 : ℕ) : ℤ)) := hbound hN1 hNn hNm
    _ < ε := hN₀ _ (le_max_left _ _)

-- the limit polynomial reduces to the original factor mod p
theorem limit_red {p : ℕ} [Fact p.Prime] {G : ℕ → Polynomial ℤ} {g₀ : Polynomial ℤ}
    (hG : ∀ k, 1 ≤ k → (G k).Monic ∧ (G k).natDegree = g₀.natDegree ∧
      (∃ a, G k - g₀ = C (p : ℤ) * a))
    (hcompat : ∀ k, 1 ≤ k → ∃ a, G (k + 1) - G k = C ((p : ℤ) ^ k) * a)
    {Glim : Polynomial (PadicInt p)}
    (hconv : ∀ i, Tendsto (fun n => ((G n).coeff i : PadicInt p)) atTop
      (𝓝 (Glim.coeff i))) :
    Glim.map padicRed = g₀.map (Int.castRingHom (ZMod p)) := by
  apply Polynomial.ext
  intro i
  rw [coeff_map, coeff_map]
  have h1 : padicRed (Glim.coeff i) = ((G 1).coeff i : ZMod p) := by
    have hlim := hconv i
    have hbound : ‖Glim.coeff i - ((G 1).coeff i : PadicInt p)‖ ≤
        (p : ℝ) ^ (-(1 : ℤ)) := by
      have hnorm_tendsto : Tendsto
          (fun m => ‖((G m).coeff i : PadicInt p) - ((G 1).coeff i : PadicInt p)‖) atTop
          (𝓝 ‖Glim.coeff i - ((G 1).coeff i : PadicInt p)‖) :=
        (hlim.sub_const _).norm
      have hev : (fun m => ‖((G m).coeff i : PadicInt p) -
            ((G 1).coeff i : PadicInt p)‖) ≤ᶠ[atTop]
          (fun _ => (p : ℝ) ^ (-(1 : ℤ))) := by
        filter_upwards [eventually_ge_atTop 1] with m hm
        have hdvd : (p : ℤ) ^ 1 ∣ (G m).coeff i - (G 1).coeff i := by
          obtain ⟨c, hc⟩ := compat_sub_dvd hcompat (by norm_num : (1 : ℕ) ≤ 1) hm
          have h1 : (G m).coeff i - (G 1).coeff i = (p : ℤ) ^ 1 * c.coeff i := by
            rw [← coeff_sub, hc, coeff_C_mul]
          rw [h1]
          exact dvd_mul_right _ _
        have hcast : ((G m).coeff i : PadicInt p) - ((G 1).coeff i : PadicInt p) =
            (((G m).coeff i - (G 1).coeff i : ℤ) : PadicInt p) := by rw [Int.cast_sub]
        rw [hcast]
        exact (PadicInt.norm_int_le_pow_iff_dvd).mpr hdvd
      exact le_of_tendsto_of_tendsto hnorm_tendsto tendsto_const_nhds hev
    have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
    have hlt : (p : ℝ) ^ (-(1 : ℤ)) < 1 := by
      have e : (p : ℝ) ^ (-(1 : ℤ)) = (p : ℝ)⁻¹ := by rw [zpow_neg, zpow_one]
      rw [e]
      exact inv_lt_one_of_one_lt₀ hp1
    have hdvd : (p : PadicInt p) ∣ Glim.coeff i - ((G 1).coeff i : PadicInt p) :=
      (PadicInt.norm_lt_one_iff_dvd _).mp (lt_of_le_of_lt hbound hlt)
    have hmem : Glim.coeff i - ((G 1).coeff i : PadicInt p) ∈
        RingHom.ker (PadicInt.toZModPow 1) := by
      rw [PadicInt.ker_toZModPow]
      obtain ⟨w, hw⟩ := hdvd
      refine Ideal.mem_span_singleton.mpr ⟨w, ?_⟩
      rw [pow_one]
      exact hw
    have hker : PadicInt.toZModPow 1 (Glim.coeff i - ((G 1).coeff i : PadicInt p)) = 0 :=
      hmem
    rw [map_sub] at hker
    have hEq : PadicInt.toZModPow 1 (Glim.coeff i) =
        PadicInt.toZModPow 1 (((G 1).coeff i : ℤ_[p])) := sub_eq_zero.mp hker
    calc padicRed (Glim.coeff i)
        = (ZMod.castHom (show p ∣ p ^ 1 from ⟨1, by simp⟩) (ZMod p))
            (PadicInt.toZModPow 1 (Glim.coeff i)) := rfl
      _ = (ZMod.castHom (show p ∣ p ^ 1 from ⟨1, by simp⟩) (ZMod p))
            (PadicInt.toZModPow 1 (((G 1).coeff i : ℤ_[p]))) := by rw [hEq]
      _ = ((G 1).coeff i : ZMod p) := by rw [map_intCast, map_intCast]
  have h2 : ((G 1).coeff i : ZMod p) = ((g₀.coeff i : ℤ) : ZMod p) := by
    obtain ⟨a, ha⟩ := (hG 1 (by norm_num)).2.2
    have hmap : (G 1).map (Int.castRingHom (ZMod p)) =
        g₀.map (Int.castRingHom (ZMod p)) := map_eq_of_sub_C_mul a ha
    have h3 := congrArg (fun q : Polynomial (ZMod p) => q.coeff i) hmap
    rwa [coeff_map, coeff_map] at h3
  exact h1.trans h2

-- a compatible family has a p-adic limit polynomial, monic of the same degree
theorem limit_poly_of_compat {p : ℕ} [Fact p.Prime] {G : ℕ → Polynomial ℤ}
    {g₀ : Polynomial ℤ}
    (hG : ∀ k, 1 ≤ k → (G k).Monic ∧ (G k).natDegree = g₀.natDegree ∧
      (∃ a, G k - g₀ = C (p : ℤ) * a))
    (hcompat : ∀ k, 1 ≤ k → ∃ a, G (k + 1) - G k = C ((p : ℤ) ^ k) * a) :
    ∃ Glim : Polynomial (PadicInt p), Glim.Monic ∧ Glim.natDegree = g₀.natDegree ∧
      Glim.map padicRed = g₀.map (Int.castRingHom (ZMod p)) ∧
      (∀ i, Tendsto (fun n => ((G n).coeff i : PadicInt p)) atTop
        (𝓝 (Glim.coeff i))) := by
  choose clim hclim using fun i =>
    cauchySeq_tendsto_of_complete (coeff_cauchy_of_compat hcompat i)
  set d := g₀.natDegree with hd
  set Glim : Polynomial (PadicInt p) :=
    ∑ i ∈ Finset.range (d + 1), C (clim i) * X ^ i with hGlim
  have hclim_d : clim d = 1 := by
    have hev : (fun n => ((G n).coeff d : PadicInt p)) =ᶠ[atTop]
        (fun _ => (1 : PadicInt p)) := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hmn := (hG n hn).1
      have hnd := (hG n hn).2.1
      have hcoeff : (G n).coeff d = 1 := by
        rw [← hnd]
        exact hmn.coeff_natDegree
      rw [hcoeff]
      simp
    have h1 : Tendsto (fun n => ((G n).coeff d : PadicInt p)) atTop (𝓝 1) :=
      (tendsto_congr' hev).mpr tendsto_const_nhds
    exact tendsto_nhds_unique (hclim d) h1
  have hcoeff_le : ∀ i, i ≤ d → Glim.coeff i = clim i := by
    intro i hi
    rw [hGlim, Polynomial.finsetSum_coeff]
    simp only [coeff_C_mul_X_pow]
    rw [Finset.sum_ite_eq]
    rw [if_pos (Finset.mem_range.mpr (by omega))]
  have hnat_le : Glim.natDegree ≤ d := by
    rw [hGlim]
    apply natDegree_sum_le_of_forall_le
    intro i hi
    refine le_trans (natDegree_C_mul_X_pow_le _ _) ?_
    simp only [Finset.mem_range] at hi
    omega
  have hcoeff_gt : ∀ i, d < i → Glim.coeff i = 0 :=
    fun i hi => Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hnat_le hi)
  have hnat : Glim.natDegree = d :=
    le_antisymm hnat_le (Polynomial.le_natDegree_of_ne_zero (by
      rw [hcoeff_le d le_rfl, hclim_d]
      exact one_ne_zero))
  have hmonic : Glim.Monic := by
    unfold Polynomial.Monic Polynomial.leadingCoeff
    rw [hnat, hcoeff_le d le_rfl, hclim_d]
  have hconv : ∀ i, Tendsto (fun n => ((G n).coeff i : PadicInt p)) atTop
      (𝓝 (Glim.coeff i)) := by
    intro i
    by_cases hi : i ≤ d
    · rw [hcoeff_le i hi]
      exact hclim i
    · push_neg at hi
      rw [hcoeff_gt i hi]
      have hev : (fun n => ((G n).coeff i : PadicInt p)) =ᶠ[atTop]
          (fun _ => (0 : PadicInt p)) := by
        filter_upwards [eventually_ge_atTop 1] with n hn
        have hnd := (hG n hn).2.1
        have hcoeff : (G n).coeff i = 0 :=
          Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hnd]; exact hi)
        rw [hcoeff]
        simp
      exact (tendsto_congr' hev).mpr tendsto_const_nhds
  exact ⟨Glim, hmonic, hnat, limit_red hG hcompat hconv, hconv⟩

-- main result: the coprime lift splices into a p-adic limit factor
theorem padic_limit {p : ℕ} (hp : p.Prime) [Fact p.Prime] {f g₀ h₀ : Polynomial ℤ}
    (hf : f.Monic) (hg₀ : g₀.Monic) (hh₀ : h₀.Monic)
    (hdeg : f.natDegree = g₀.natDegree + h₀.natDegree)
    (hcop : IsCoprime (g₀.map (Int.castRingHom (ZMod p)))
      (h₀.map (Int.castRingHom (ZMod p))))
    (hfh : ∃ e : Polynomial ℤ, f - g₀ * h₀ = C (p : ℤ) * e)
    (hirr : Irreducible (g₀.map (Int.castRingHom (ZMod p)))) :
    ∃ G H : ℕ → Polynomial ℤ, ∃ Glim Hlim : Polynomial (PadicInt p),
      (∀ k, 1 ≤ k → (G k).Monic ∧ (H k).Monic ∧ (G k).natDegree = g₀.natDegree ∧
        (H k).natDegree = h₀.natDegree ∧ (∃ e, f - G k * H k = C ((p : ℤ) ^ k) * e) ∧
        (∃ a, G k - g₀ = C (p : ℤ) * a) ∧ (∃ b, H k - h₀ = C (p : ℤ) * b) ∧
        Irreducible (G k) ∧
        ∀ g₁ h₁ : Polynomial ℤ, g₁.Monic → h₁.Monic →
          g₁.natDegree = g₀.natDegree → h₁.natDegree = h₀.natDegree →
          (∃ e₁ : Polynomial ℤ, f - g₁ * h₁ = C ((p : ℤ) ^ k) * e₁) →
          (∃ a₁ : Polynomial ℤ, g₁ - g₀ = C (p : ℤ) * a₁) →
          (∃ b₁ : Polynomial ℤ, h₁ - h₀ = C (p : ℤ) * b₁) →
          (∃ a₂ : Polynomial ℤ, g₁ - G k = C ((p : ℤ) ^ k) * a₂) ∧
          (∃ b₂ : Polynomial ℤ, h₁ - H k = C ((p : ℤ) ^ k) * b₂)) ∧
      (∀ k, 1 ≤ k → ∃ a, G (k + 1) - G k = C ((p : ℤ) ^ k) * a) ∧
      (∀ k, 1 ≤ k → ∃ b, H (k + 1) - H k = C ((p : ℤ) ^ k) * b) ∧
      Glim.Monic ∧ Hlim.Monic ∧
      Glim.natDegree = g₀.natDegree ∧ Hlim.natDegree = h₀.natDegree ∧
      Glim.map padicRed = g₀.map (Int.castRingHom (ZMod p)) ∧
      Hlim.map padicRed = h₀.map (Int.castRingHom (ZMod p)) ∧
      Glim * Hlim = f.map (Int.castRingHom (PadicInt p)) ∧
      Irreducible Glim ∧
      (∀ i, Tendsto (fun n => ((G n).coeff i : PadicInt p)) atTop
        (𝓝 (Glim.coeff i))) ∧
      (∀ i, Tendsto (fun n => ((H n).coeff i : PadicInt p)) atTop
        (𝓝 (Hlim.coeff i))) := by
  obtain ⟨G, H, hGH, hcompatG, hcompatH⟩ :=
    coprime_lift_compat_family hp hf hg₀ hh₀ hdeg hcop hfh hirr
  have hGG : ∀ k, 1 ≤ k → (G k).Monic ∧ (G k).natDegree = g₀.natDegree ∧
      (∃ a, G k - g₀ = C (p : ℤ) * a) := by
    intro k hk
    obtain ⟨a, _b, c, _d, _e, f, _g, _h, _i⟩ := hGH k hk
    exact ⟨a, c, f⟩
  have hHH : ∀ k, 1 ≤ k → (H k).Monic ∧ (H k).natDegree = h₀.natDegree ∧
      (∃ b, H k - h₀ = C (p : ℤ) * b) := by
    intro k hk
    obtain ⟨_a, b, _c, d, _e, _f, g, _h, _i⟩ := hGH k hk
    exact ⟨b, d, g⟩
  obtain ⟨Glim, hGmonic, hGnat, hGred, hconvG⟩ := limit_poly_of_compat hGG hcompatG
  obtain ⟨Hlim, hHmonic, hHnat, hHred, hconvH⟩ := limit_poly_of_compat hHH hcompatH
  have hGirr : Irreducible Glim := by
    apply Monic.irreducible_of_irreducible_map padicRed Glim hGmonic
    rw [hGred]
    exact hirr
  have hprod : Glim * Hlim = f.map (Int.castRingHom (PadicInt p)) := by
    apply Polynomial.ext
    intro i
    have hbound : ∀ n, 1 ≤ n →
        ‖((G n * H n).coeff i : PadicInt p) - ((f.coeff i : ℤ) : PadicInt p)‖ ≤
          (p : ℝ) ^ (-(n : ℤ)) := by
      intro n hn
      obtain ⟨e, he⟩ := (hGH n hn).2.2.2.2.1
      have hce : (G n * H n).coeff i = f.coeff i - (p : ℤ) ^ n * e.coeff i := by
        have h1 : (f - G n * H n).coeff i = (C ((p : ℤ) ^ n) * e).coeff i := by
          rw [he]
        rw [coeff_sub, coeff_C_mul] at h1
        linarith
      have hdiff : ((G n * H n).coeff i : PadicInt p) - ((f.coeff i : ℤ) : PadicInt p) =
          (((G n * H n).coeff i - f.coeff i : ℤ) : PadicInt p) := by rw [Int.cast_sub]
      rw [hdiff, hce]
      have hdvd : (p : ℤ) ^ n ∣ f.coeff i - (p : ℤ) ^ n * e.coeff i - f.coeff i := by
        have h2 : f.coeff i - (p : ℤ) ^ n * e.coeff i - f.coeff i =
            -((p : ℤ) ^ n * e.coeff i) := by ring
        rw [h2]
        exact dvd_neg.mpr (dvd_mul_right _ _)
      exact (PadicInt.norm_int_le_pow_iff_dvd).mpr hdvd
    have hpow_tendsto : Tendsto (fun n : ℕ => (p : ℝ) ^ (-(n : ℤ))) atTop (𝓝 0) := by
      have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
      have h1 : Tendsto (fun n : ℕ => ((p : ℝ)⁻¹) ^ n) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr (Nat.cast_nonneg p))
          (inv_lt_one_of_one_lt₀ hp1)
      have h2 : (fun n : ℕ => (p : ℝ) ^ (-(n : ℤ))) = (fun n : ℕ => ((p : ℝ)⁻¹) ^ n) := by
        funext n
        rw [zpow_neg, zpow_natCast, inv_pow]
      rw [h2]
      exact h1
    have htarget : Tendsto (fun n => ((G n * H n).coeff i : PadicInt p)) atTop
        (𝓝 ((f.coeff i : ℤ) : PadicInt p)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N₀, hN₀⟩ :=
        Filter.eventually_atTop.mp (hpow_tendsto.eventually (Iio_mem_nhds hε))
      refine ⟨max N₀ 1, fun n hn => ?_⟩
      have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
      rw [dist_eq_norm]
      exact lt_of_le_of_lt (hbound n hn1) (hN₀ n (le_trans (le_max_left _ _) hn))
    have hprod_conv : Tendsto (fun n => ((G n * H n).coeff i : PadicInt p)) atTop
        (𝓝 ((Glim * Hlim).coeff i)) := by
      simp only [coeff_mul]
      have hev : (fun n => ((∑ x ∈ Finset.HasAntidiagonal.antidiagonal i,
              (G n).coeff x.1 * (H n).coeff x.2 : ℤ) : PadicInt p)) =ᶠ[atTop]
          (fun n => ∑ x ∈ Finset.HasAntidiagonal.antidiagonal i,
              ((G n).coeff x.1 : PadicInt p) * ((H n).coeff x.2 : PadicInt p)) := by
        filter_upwards with n
        push_cast
        rfl
      rw [tendsto_congr' hev]
      apply tendsto_finsetSum
      intro x _
      exact (hconvG x.1).mul (hconvH x.2)
    rw [coeff_map]
    exact tendsto_nhds_unique hprod_conv htarget
  exact ⟨G, H, Glim, Hlim, hGH, hcompatG, hcompatH, hGmonic, hHmonic, hGnat, hHnat,
    hGred, hHred, hprod, hGirr, hconvG, hconvH⟩
-- W143 additions: concrete X^n - 1 input, finite level packaging, limit uniqueness

-- the reduction map from ZMod (p^a) to the prime field
noncomputable def zmodPowRed {p a : ℕ} (hp : p.Prime) (ha : 1 ≤ a) :
    ZMod (p ^ a) →+* ZMod p :=
  ZMod.castHom (show p ∣ p ^ a from ⟨p ^ (a - 1), by
    conv_lhs => rw [show a = (a - 1) + 1 from by omega, pow_succ]
    ring⟩) (ZMod p)

-- separability of X^n - 1 over the prime field when p does not divide n
theorem xn1_separable {p n : ℕ} [Fact p.Prime] (hn : ¬ p ∣ n) :
    (X ^ n - 1 : Polynomial (ZMod p)).Separable := by
  rw [Polynomial.X_pow_sub_one_separable_iff]
  intro h0
  exact hn ((CharP.cast_eq_zero_iff (ZMod p) p n).mp h0)

-- a monic irreducible factor of X^n - 1 has a monic complementary factor,
-- coprime to it, with degrees adding up
theorem xn1_complementary {p n : ℕ} [Fact p.Prime] (hn : ¬ p ∣ n)
    {h₁ : Polynomial (ZMod p)} (h₁mon : h₁.Monic) (h₁irr : Irreducible h₁)
    (h₁dvd : h₁ ∣ X ^ n - 1) :
    ∃ h₀ : Polynomial (ZMod p), h₀.Monic ∧ h₁ * h₀ = X ^ n - 1 ∧
      (X ^ n - 1 : Polynomial (ZMod p)).natDegree = h₁.natDegree + h₀.natDegree ∧
      IsCoprime h₁ h₀ := by
  have hn1 : 1 ≤ n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; exact absurd (dvd_zero p) hn
    · exact h
  obtain ⟨h₀, hh₀⟩ := h₁dvd
  have hfmon : (X ^ n - 1 : Polynomial (ZMod p)).Monic := by
    have h := Polynomial.monic_X_pow_sub (p := (1 : Polynomial (ZMod p))) (n := n)
      (by rw [degree_one]; exact_mod_cast hn1)
    simpa using h
  have h₀mon : h₀.Monic := h₁mon.of_mul_monic_left (by rw [← hh₀]; exact hfmon)
  have h₁ne : h₁ ≠ 0 := h₁irr.ne_zero
  have h₀ne : h₀ ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hh₀
    exact hfmon.ne_zero hh₀
  have hdeg : (X ^ n - 1 : Polynomial (ZMod p)).natDegree =
      h₁.natDegree + h₀.natDegree := by
    rw [hh₀, natDegree_mul h₁ne h₀ne]
  have hsep : (X ^ n - 1 : Polynomial (ZMod p)).Separable := xn1_separable hn
  have hcop : IsCoprime h₁ h₀ := by
    have hsep' : (h₁ * h₀).Separable := by rw [← hh₀]; exact hsep
    exact hsep'.isCoprime
  exact ⟨h₀, h₀mon, hh₀.symm, hdeg, hcop⟩

-- two integer polynomials with the same image in ZMod m differ by a multiple of m
theorem exists_C_mul_of_map_eq_zmod {m : ℕ} {f g : Polynomial ℤ}
    (h : f.map (Int.castRingHom (ZMod m)) =
      g.map (Int.castRingHom (ZMod m))) :
    ∃ w : Polynomial ℤ, f - g = C (m : ℤ) * w := by
  obtain ⟨w, hw⟩ := (C_dvd_iff_dvd_coeff (m : ℤ) (f - g)).mpr (fun i => by
    have hi : (((f - g).coeff i : ℤ) : ZMod m) = 0 := by
      have h1 : ((f - g).map (Int.castRingHom (ZMod m))).coeff i = 0 := by
        rw [Polynomial.map_sub, h]
        simp
      rwa [coeff_map] at h1
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd ((f - g).coeff i) m).mp hi)
  exact ⟨w, hw⟩

-- a monic polynomial over ZMod m lifts to a monic integer polynomial of the same degree
theorem exists_monic_int_lift_zmod {m : ℕ} (hm : 1 < m) {q : Polynomial (ZMod m)}
    (hq : q.Monic) :
    ∃ a : Polynomial ℤ, a.map (Int.castRingHom (ZMod m)) = q ∧ a.Monic ∧
      a.natDegree = q.natDegree := by
  haveI : NeZero m := ⟨by omega⟩
  haveI : Fact (1 < m) := ⟨hm⟩
  set s : Polynomial ℤ :=
    ∑ i ∈ Finset.range (q.natDegree + 1), C ((q.coeff i).val : ℤ) * X ^ i with hs
  have hnat : s.natDegree ≤ q.natDegree := by
    rw [hs]
    apply natDegree_sum_le_of_forall_le
    intro i hi
    apply le_trans (natDegree_C_mul_X_pow_le _ _)
    simp only [Finset.mem_range] at hi
    omega
  have hmap : s.map (Int.castRingHom (ZMod m)) = q := by
    have h1 : (∑ i ∈ Finset.range (q.natDegree + 1), C ((q.coeff i).val : ℤ) * X ^ i).map
        (Int.castRingHom (ZMod m)) =
        ∑ i ∈ Finset.range (q.natDegree + 1), C (q.coeff i) * X ^ i := by
      rw [Polynomial.map_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
        show (Int.castRingHom (ZMod m)) ((q.coeff i).val : ℤ) = q.coeff i from by simp]
    rw [hs, h1, ← as_sum_range_C_mul_X_pow q]
  have hcoeff : s.coeff q.natDegree = 1 := by
    rw [hs, Polynomial.finsetSum_coeff]
    simp only [coeff_C_mul_X_pow]
    rw [Finset.sum_ite_eq]
    rw [if_pos (Finset.mem_range.mpr (by omega))]
    rw [hq.coeff_natDegree, ZMod.val_one]
    simp
  have hnat2 : s.natDegree = q.natDegree :=
    le_antisymm hnat (le_natDegree_of_ne_zero (by rw [hcoeff]; exact one_ne_zero))
  have hmonic : s.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hnat2, hcoeff]
  exact ⟨s, hmap, hmonic, hnat2⟩

-- the concrete input for coprime_lift: integer lifts of an irreducible factor
-- of X^n - 1 and its complement, satisfying every hypothesis of coprime_lift
theorem xn1_lift_input {p n : ℕ} (hp : p.Prime) (hn : ¬ p ∣ n)
    {h₁ h₀p : Polynomial (ZMod p)} (h₁mon : h₁.Monic) (h₀pmon : h₀p.Monic)
    (hh : h₁ * h₀p = X ^ n - 1)
    (hdeg : (X ^ n - 1 : Polynomial (ZMod p)).natDegree = h₁.natDegree + h₀p.natDegree)
    (hcop : IsCoprime h₁ h₀p) :
    ∃ g₀ h₀ : Polynomial ℤ, g₀.Monic ∧ h₀.Monic ∧
      g₀.map (Int.castRingHom (ZMod p)) = h₁ ∧
      h₀.map (Int.castRingHom (ZMod p)) = h₀p ∧
      g₀.natDegree = h₁.natDegree ∧ h₀.natDegree = h₀p.natDegree ∧
      (X ^ n - 1 : Polynomial ℤ).natDegree = g₀.natDegree + h₀.natDegree ∧
      IsCoprime (g₀.map (Int.castRingHom (ZMod p)))
        (h₀.map (Int.castRingHom (ZMod p))) ∧
      (∃ e : Polynomial ℤ, (X ^ n - 1 : Polynomial ℤ) - g₀ * h₀ = C (p : ℤ) * e) := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hp1 : 1 < p := hp.one_lt
  obtain ⟨g₀, hg₀map, hg₀mon, hg₀nat⟩ := exists_monic_int_lift_zmod hp1 h₁mon
  obtain ⟨h₀, hh₀map, hh₀mon, hh₀nat⟩ := exists_monic_int_lift_zmod hp1 h₀pmon
  have hfnat : (X ^ n - 1 : Polynomial ℤ).natDegree = n := by
    have h := natDegree_X_pow_sub_C (1 : ℤ) (n := n)
    simpa using h
  have hfnatp : (X ^ n - 1 : Polynomial (ZMod p)).natDegree = n := by
    have h := natDegree_X_pow_sub_C (1 : ZMod p) (n := n)
    simpa using h
  refine ⟨g₀, h₀, hg₀mon, hh₀mon, hg₀map, hh₀map, hg₀nat, hh₀nat, ?_, ?_, ?_⟩
  · rw [hfnat, hg₀nat, hh₀nat, ← hfnatp]
    exact hdeg
  · rw [hg₀map, hh₀map]
    exact hcop
  · have hmap : (X ^ n - 1 : Polynomial ℤ).map (Int.castRingHom (ZMod p)) =
        (g₀ * h₀).map (Int.castRingHom (ZMod p)) := by
      rw [Polynomial.map_mul, hg₀map, hh₀map]
      have hmapf : (X ^ n - 1 : Polynomial ℤ).map (Int.castRingHom (ZMod p)) =
          (X ^ n - 1 : Polynomial (ZMod p)) := by simp
      rw [hmapf, hh]
    exact exists_C_mul_of_map_eq hmap

-- the reduction map sends an element to its value mod p
theorem castHom_zmod_pow_apply_val {p a : ℕ} (hp : p.Prime) (ha : 1 ≤ a)
    (x : ZMod (p ^ a)) :
    zmodPowRed hp ha x = ((x.val : ℕ) : ZMod p) := by
  haveI : NeZero (p ^ a) := ⟨pow_ne_zero a hp.ne_zero⟩
  have h1 : ((x.val : ℕ) : ZMod (p ^ a)) = x := by simp
  unfold zmodPowRed
  conv_lhs => rw [← h1]
  rw [map_natCast]

-- an element of ZMod (p^a) whose reduction mod p is a unit is itself a unit
theorem isUnit_zmod_pow_of_isUnit_cast {p a : ℕ} (hp : p.Prime) (ha : 1 ≤ a)
    {x : ZMod (p ^ a)}
    (h : IsUnit (zmodPowRed hp ha x)) : IsUnit x := by
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : NeZero (p ^ a) := ⟨pow_ne_zero a hp.ne_zero⟩
  rw [castHom_zmod_pow_apply_val hp ha x] at h
  have hne : ((x.val : ℕ) : ZMod p) ≠ 0 := h.ne_zero
  have hndvd : ¬ p ∣ x.val := by
    intro hd
    exact hne ((CharP.cast_eq_zero_iff (ZMod p) p x.val).mpr hd)
  have hcop : Nat.Coprime x.val (p ^ a) := by
    rw [Nat.coprime_pow_right_iff (by omega : 0 < a)]
    exact ((Nat.Prime.coprime_iff_not_dvd hp).mpr hndvd).symm
  refine ⟨ZMod.unitOfCoprime x.val hcop, ?_⟩
  rw [ZMod.coe_unitOfCoprime]
  simp

-- a polynomial over ZMod (p^a) whose reduction mod p is a unit is itself a unit:
-- its constant term is a unit and its higher coefficients are nilpotent
theorem isUnit_of_map_isUnit_zmod_pow {p a : ℕ} (hp : p.Prime) (ha : 1 ≤ a)
    {u : Polynomial (ZMod (p ^ a))}
    (h : IsUnit (u.map (zmodPowRed hp ha))) :
    IsUnit u := by
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : NeZero (p ^ a) := ⟨pow_ne_zero a hp.ne_zero⟩
  obtain ⟨c, hcunit, hcq⟩ := Polynomial.isUnit_iff.mp h
  have hcoeff0 : IsUnit (u.coeff 0) := by
    apply isUnit_zmod_pow_of_isUnit_cast hp ha
    have h2 := congrArg (fun r : Polynomial (ZMod p) => r.coeff 0) hcq
    rw [coeff_map, coeff_C_zero] at h2
    rw [h2.symm]
    exact hcunit
  have hnilp : ∀ i : ℕ, i ≠ 0 → IsNilpotent (u.coeff i) := by
    intro i hi
    have e1 : zmodPowRed hp ha (u.coeff i) = 0 := by
      have h2 := congrArg (fun r : Polynomial (ZMod p) => r.coeff i) hcq
      rw [coeff_map, coeff_C_ne_zero hi] at h2
      exact h2.symm
    rw [castHom_zmod_pow_apply_val hp ha (u.coeff i)] at e1
    have hdvd : p ∣ (u.coeff i).val := (CharP.cast_eq_zero_iff (ZMod p) p _).mp e1
    obtain ⟨t, ht⟩ := hdvd
    have e2 : u.coeff i = (p : ZMod (p ^ a)) * ((t : ℕ) : ZMod (p ^ a)) := by
      have h1 : (((u.coeff i).val : ℕ) : ZMod (p ^ a)) = u.coeff i := by simp
      rw [← h1, ht]
      push_cast
      ring
    rw [e2]
    refine ⟨a, ?_⟩
    rw [mul_pow]
    have hp0 : (p : ZMod (p ^ a)) ^ a = 0 := by
      have h1 : ((p ^ a : ℕ) : ZMod (p ^ a)) = 0 := ZMod.natCast_self (p ^ a)
      have h2 : (p : ZMod (p ^ a)) ^ a = ((p ^ a : ℕ) : ZMod (p ^ a)) := by
        push_cast
        ring
      rw [h2, h1]
    rw [hp0, zero_mul]
  exact (Polynomial.isUnit_iff_coeff_isUnit_isNilpotent).mpr ⟨hcoeff0, hnilp⟩

-- a monic polynomial over ZMod (p^a) with irreducible reduction mod p is irreducible
theorem monic_irreducible_of_irreducible_map_zmod_pow {p a : ℕ} (hp : p.Prime)
    (ha : 1 ≤ a) {q : Polynomial (ZMod (p ^ a))} (hq : q.Monic)
    (hirr : Irreducible (q.map (zmodPowRed hp ha))) :
    Irreducible q := by
  refine ⟨?_, ?_⟩
  · intro hunit
    have h2 : IsUnit (q.map (zmodPowRed hp ha)) :=
      hunit.map (Polynomial.mapRingHom (zmodPowRed hp ha))
    exact hirr.not_isUnit h2
  · intro u v huv
    have hmap : (u.map (zmodPowRed hp ha)) * (v.map (zmodPowRed hp ha)) =
        q.map (zmodPowRed hp ha) := by
      rw [← Polynomial.map_mul, huv]
    obtain hunit | hunit := hirr.isUnit_or_isUnit hmap.symm
    · exact Or.inl (isUnit_of_map_isUnit_zmod_pow hp ha hunit)
    · exact Or.inr (isUnit_of_map_isUnit_zmod_pow hp ha hunit)

-- finite level uniqueness: any monic factor of the image of f over ZMod (p^k)
-- with the right degree and the right reduction mod p is the lifted factor
theorem finite_lift_unique {p : ℕ} (hp : p.Prime) {f g₀ h₀ : Polynomial ℤ}
    (hf : f.Monic) (hg₀ : g₀.Monic) (hh₀ : h₀.Monic)
    (hdeg : f.natDegree = g₀.natDegree + h₀.natDegree)
    (hcop : IsCoprime (g₀.map (Int.castRingHom (ZMod p)))
      (h₀.map (Int.castRingHom (ZMod p))))
    (hfh : ∃ e : Polynomial ℤ, f - g₀ * h₀ = C (p : ℤ) * e)
    {k : ℕ} (hk : 1 ≤ k)
    {g h : Polynomial ℤ}
    (hgh : g.Monic ∧ h.Monic ∧ g.natDegree = g₀.natDegree ∧ h.natDegree = h₀.natDegree ∧
      (∃ e : Polynomial ℤ, f - g * h = C ((p : ℤ) ^ k) * e) ∧
      (∃ a : Polynomial ℤ, g - g₀ = C (p : ℤ) * a) ∧
      (∃ b : Polynomial ℤ, h - h₀ = C (p : ℤ) * b) ∧
      ∀ g₁ h₁ : Polynomial ℤ, g₁.Monic → h₁.Monic →
        g₁.natDegree = g₀.natDegree → h₁.natDegree = h₀.natDegree →
        (∃ e₁ : Polynomial ℤ, f - g₁ * h₁ = C ((p : ℤ) ^ k) * e₁) →
        (∃ a₁ : Polynomial ℤ, g₁ - g₀ = C (p : ℤ) * a₁) →
        (∃ b₁ : Polynomial ℤ, h₁ - h₀ = C (p : ℤ) * b₁) →
        (∃ a₂ : Polynomial ℤ, g₁ - g = C ((p : ℤ) ^ k) * a₂) ∧
        (∃ b₂ : Polynomial ℤ, h₁ - h = C ((p : ℤ) ^ k) * b₂)) :
    ∀ h' : Polynomial (ZMod (p ^ k)), h'.Monic → h'.natDegree = g₀.natDegree →
      h' ∣ f.map (Int.castRingHom (ZMod (p ^ k))) →
      h'.map (zmodPowRed hp hk) = g₀.map (Int.castRingHom (ZMod p)) →
      h' = g.map (Int.castRingHom (ZMod (p ^ k))) := by
  haveI : Fact p.Prime := ⟨hp⟩
  obtain ⟨hgmon, hhmon, hgnat, hhnat, hdiv, hga, hgb, huniq⟩ := hgh
  intro h' h'mon h'nat h'dvd h'red
  have hpk : 1 < p ^ k := by
    calc 1 < p ^ 1 := by rw [pow_one]; exact hp.one_lt
      _ ≤ p ^ k := Nat.pow_le_pow_right hp.pos hk
  haveI : Fact (1 < p ^ k) := ⟨hpk⟩
  haveI : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
  obtain ⟨g', hg'map, hg'mon, hg'nat⟩ := exists_monic_int_lift_zmod hpk h'mon
  obtain ⟨k', hk'⟩ := h'dvd
  have hfmapmon : (f.map (Int.castRingHom (ZMod (p ^ k)))).Monic := hf.map _
  have k'mon : k'.Monic := h'mon.of_mul_monic_left (by rw [← hk']; exact hfmapmon)
  obtain ⟨h'', hh''map, hh''mon, hh''nat⟩ := exists_monic_int_lift_zmod hpk k'mon
  have hk'nat : k'.natDegree = h₀.natDegree := by
    have e1 : (h' * k').natDegree = h'.natDegree + k'.natDegree :=
      h'mon.natDegree_mul k'mon
    have e2 : (h' * k').natDegree = f.natDegree := by
      rw [← hk']
      exact hf.natDegree_map _
    omega
  obtain ⟨e₁, he₁⟩ := exists_C_mul_of_map_eq_zmod (m := p ^ k) (f := f)
    (g := g' * h'') (by
      rw [Polynomial.map_mul, hg'map, hh''map]
      exact hk')
  have he₁' : f - g' * h'' = C ((p : ℤ) ^ k) * e₁ := by
    rw [Nat.cast_pow] at he₁
    exact he₁
  have hcomp : (zmodPowRed hp hk).comp (Int.castRingHom (ZMod (p ^ k))) =
      Int.castRingHom (ZMod p) := by
    unfold zmodPowRed
    ext x
    simp
  have hg'mod : g'.map (Int.castRingHom (ZMod p)) = g₀.map (Int.castRingHom (ZMod p)) := by
    have e1 : g'.map (Int.castRingHom (ZMod p)) =
        (g'.map (Int.castRingHom (ZMod (p ^ k)))).map (zmodPowRed hp hk) := by
      rw [Polynomial.map_map, hcomp]
    rw [e1, hg'map, h'red]
  obtain ⟨a', ha'⟩ := exists_C_mul_of_map_eq hg'mod
  have hprod : (f.map (Int.castRingHom (ZMod p))) =
      (g₀.map (Int.castRingHom (ZMod p))) * (h₀.map (Int.castRingHom (ZMod p))) := by
    obtain ⟨e, he⟩ := hfh
    have hmap : (f - g₀ * h₀).map (Int.castRingHom (ZMod p)) = 0 := by
      have hz : ((p : ℕ) : ZMod p) = 0 := ZMod.natCast_self p
      rw [he, Polynomial.map_mul, Polynomial.map_C, map_natCast, hz]
      simp
    rw [Polynomial.map_sub, Polynomial.map_mul, sub_eq_zero] at hmap
    exact hmap
  have hprod2 : (f.map (Int.castRingHom (ZMod p))) =
      (g₀.map (Int.castRingHom (ZMod p))) *
        (h''.map (Int.castRingHom (ZMod p))) := by
    have e1 : ((f.map (Int.castRingHom (ZMod (p ^ k)))).map (zmodPowRed hp hk)) =
        ((h' * k').map (zmodPowRed hp hk)) := by rw [hk']
    rw [Polynomial.map_mul, h'red, Polynomial.map_map, hcomp] at e1
    have e2 : (k'.map (zmodPowRed hp hk)) = h''.map (Int.castRingHom (ZMod p)) := by
      have e3 : ((h''.map (Int.castRingHom (ZMod (p ^ k)))).map (zmodPowRed hp hk)) =
          h''.map (Int.castRingHom (ZMod p)) := by
        rw [Polynomial.map_map, hcomp]
      rw [hh''map] at e3
      exact e3
    rw [e2] at e1
    exact e1
  have hne : g₀.map (Int.castRingHom (ZMod p)) ≠ 0 :=
    (hg₀.map (Int.castRingHom (ZMod p))).ne_zero
  have hcan : (g₀.map (Int.castRingHom (ZMod p))) * (h₀.map (Int.castRingHom (ZMod p))) =
      (g₀.map (Int.castRingHom (ZMod p))) * (h''.map (Int.castRingHom (ZMod p))) := by
    rw [← hprod, ← hprod2]
  have hmod2 : h''.map (Int.castRingHom (ZMod p)) = h₀.map (Int.castRingHom (ZMod p)) :=
    (mul_left_cancel₀ hne hcan).symm
  obtain ⟨b', hb'⟩ := exists_C_mul_of_map_eq hmod2
  obtain ⟨⟨a₂, ha₂⟩, ⟨_b₂, _hb₂⟩⟩ := huniq g' h'' hg'mon hh''mon
    (by rw [hg'nat, h'nat]) (by rw [hh''nat, hk'nat]) ⟨e₁, he₁'⟩ ⟨a', ha'⟩ ⟨b', hb'⟩
  have hz : ((p : ℕ) : ZMod (p ^ k)) ^ k = 0 := by
    rw [← Nat.cast_pow]
    exact ZMod.natCast_self (p ^ k)
  have hmap : (g' - g).map (Int.castRingHom (ZMod (p ^ k))) = 0 := by
    rw [ha₂, Polynomial.map_mul, Polynomial.map_C, map_pow, map_natCast, hz]
    simp
  rw [Polynomial.map_sub, hg'map, sub_eq_zero] at hmap
  exact hmap

-- the finite level package for X^n - 1: a unique monic irreducible factor
-- over ZMod (p^a) lifting h₁ and dividing X^n - 1
theorem xn1_finite_lift {p n a : ℕ} (hp : p.Prime) (hn : ¬ p ∣ n) (ha : 1 ≤ a)
    {h₁ : Polynomial (ZMod p)} (h₁mon : h₁.Monic) (h₁irr : Irreducible h₁)
    (h₁dvd : h₁ ∣ X ^ n - 1) :
    ∃ hₐ : Polynomial (ZMod (p ^ a)), hₐ.Monic ∧ hₐ ∣ X ^ n - 1 ∧
      hₐ.natDegree = h₁.natDegree ∧
      hₐ.map (zmodPowRed hp ha) = h₁ ∧
      Irreducible hₐ ∧
      ∀ h' : Polynomial (ZMod (p ^ a)), h'.Monic → h'.natDegree = h₁.natDegree →
        h' ∣ X ^ n - 1 → h'.map (zmodPowRed hp ha) = h₁ → h' = hₐ := by
  haveI : Fact p.Prime := ⟨hp⟩
  obtain ⟨h₀p, h₀pmon, hh₀p, hdegp, hcop⟩ := xn1_complementary hn h₁mon h₁irr h₁dvd
  obtain ⟨g₀, h₀, hg₀mon, hh₀mon, hg₀map, hh₀map, hg₀nat, hh₀nat, hdegn, hcop', herr0⟩ :=
    xn1_lift_input hp hn h₁mon h₀pmon hh₀p hdegp hcop
  have hfmon : (X ^ n - 1 : Polynomial ℤ).Monic := by
    have hn1 : 1 ≤ n := by
      rcases Nat.eq_zero_or_pos n with h | h
      · subst h; exact absurd (dvd_zero p) hn
      · exact h
    have h := Polynomial.monic_X_pow_sub (p := (1 : Polynomial ℤ)) (n := n)
      (by rw [degree_one]; exact_mod_cast hn1)
    simpa using h
  obtain ⟨g, h, hgmon, hhmon, hgnat, hhnat, hdiv, hga, hgb, huniq⟩ :=
    coprime_lift hp hfmon hg₀mon hh₀mon hdegn hcop' herr0 a ha
  have hpa : 1 < p ^ a := by
    calc 1 < p ^ 1 := by rw [pow_one]; exact hp.one_lt
      _ ≤ p ^ a := Nat.pow_le_pow_right hp.pos ha
  haveI : Fact (1 < p ^ a) := ⟨hpa⟩
  set hₐ : Polynomial (ZMod (p ^ a)) := g.map (Int.castRingHom (ZMod (p ^ a))) with hhₐdef
  have hfmap : (X ^ n - 1 : Polynomial ℤ).map (Int.castRingHom (ZMod (p ^ a))) =
      (X ^ n - 1 : Polynomial (ZMod (p ^ a))) := by simp
  have hz : ((p : ℕ) : ZMod (p ^ a)) ^ a = 0 := by
    rw [← Nat.cast_pow]
    exact ZMod.natCast_self (p ^ a)
  have hprod : (X ^ n - 1 : Polynomial ℤ).map (Int.castRingHom (ZMod (p ^ a))) =
      g.map (Int.castRingHom (ZMod (p ^ a))) * h.map (Int.castRingHom (ZMod (p ^ a))) := by
    obtain ⟨e, he⟩ := hdiv
    have h0 : ((X ^ n - 1 : Polynomial ℤ) - g * h).map (Int.castRingHom (ZMod (p ^ a))) = 0 := by
      rw [he, Polynomial.map_mul, Polynomial.map_C, map_pow, map_natCast, hz]
      simp
    rw [Polynomial.map_sub, Polynomial.map_mul, sub_eq_zero] at h0
    exact h0
  have hₐmon : hₐ.Monic := hgmon.map _
  have hₐnat : hₐ.natDegree = h₁.natDegree := by
    rw [hhₐdef, hgmon.natDegree_map, hgnat, hg₀nat]
  have hcomp : (zmodPowRed hp ha).comp (Int.castRingHom (ZMod (p ^ a))) =
      Int.castRingHom (ZMod p) := by
    unfold zmodPowRed
    ext x
    simp
  have hₐred : hₐ.map (zmodPowRed hp ha) = h₁ := by
    obtain ⟨ag, hag⟩ := hga
    have e1 : hₐ.map (zmodPowRed hp ha) =
        g.map (Int.castRingHom (ZMod p)) := by
      rw [hhₐdef, Polynomial.map_map, hcomp]
    rw [e1, map_eq_of_sub_C_mul ag hag, hg₀map]
  have hₐirr : Irreducible hₐ :=
    monic_irreducible_of_irreducible_map_zmod_pow hp ha hₐmon (by rw [hₐred]; exact h₁irr)
  refine ⟨hₐ, hₐmon, ⟨h.map (Int.castRingHom (ZMod (p ^ a))), ?_⟩, hₐnat, hₐred, hₐirr, ?_⟩
  · rw [← hfmap, hhₐdef, hprod]
  · intro h' h'mon h'nat h'dvd h'red
    have h'dvd' : h' ∣ (X ^ n - 1 : Polynomial ℤ).map (Int.castRingHom (ZMod (p ^ a))) := by
      rwa [hfmap]
    have hfin := finite_lift_unique hp hfmon hg₀mon hh₀mon hdegn hcop' herr0 ha
      ⟨hgmon, hhmon, hgnat, hhnat, hdiv, hga, hgb, huniq⟩ h' h'mon
      (by rw [h'nat, ← hg₀nat]) h'dvd' (by rw [hg₀map]; exact h'red)
    rw [hhₐdef]
    exact hfin

-- the reduction map from level k to level 1 is the p-adic reduction map
theorem red_comp_toZModPow {p k : ℕ} (hp : p.Prime) [Fact p.Prime] (hk : 1 ≤ k) :
    (zmodPowRed hp hk).comp (PadicInt.toZModPow k) = padicRed := by
  have h1 := PadicInt.zmod_cast_comp_toZModPow (p := p) 1 k hk
  unfold padicRed zmodPowRed
  rw [← h1, ← RingHom.comp_assoc]
  congr 1
  exact Eq.symm (ZMod.castHom_comp _ _)

-- a p-adic integer divisible by p^n has norm at most p^(-n)
theorem norm_le_pow_of_dvd {p : ℕ} [Fact p.Prime] {x : PadicInt p} {n : ℕ}
    (h : (p : PadicInt p) ^ n ∣ x) : ‖x‖ ≤ (p : ℝ) ^ (-(n : ℤ)) := by
  obtain ⟨y, hy⟩ := h
  rw [hy, norm_mul]
  have hnormp : ‖(p : PadicInt p)‖ = (p : ℝ)⁻¹ := PadicInt.norm_p
  rw [norm_pow, hnormp]
  have heq : (p : ℝ)⁻¹ ^ n = (p : ℝ) ^ (-(n : ℤ)) := by
    rw [zpow_neg, zpow_natCast, inv_pow]
  rw [heq]
  have hle : ‖y‖ ≤ 1 := PadicInt.norm_le_one y
  have hpos : (0 : ℝ) ≤ (p : ℝ) ^ (-(n : ℤ)) := by positivity
  calc (p : ℝ) ^ (-(n : ℤ)) * ‖y‖ ≤ (p : ℝ) ^ (-(n : ℤ)) * 1 :=
        mul_le_mul_of_nonneg_left hle hpos
    _ = (p : ℝ) ^ (-(n : ℤ)) := mul_one _

-- uniqueness of the p-adic limit factor, from finite level uniqueness:
-- any other p-adic factor with the same reduction and the same complementary
-- factor is the limit produced by padic_limit
theorem padic_limit_unique {p : ℕ} (hp : p.Prime) [Fact p.Prime] {f g₀ h₀ : Polynomial ℤ}
    (hf : f.Monic) (hg₀ : g₀.Monic) (hh₀ : h₀.Monic)
    (hdeg : f.natDegree = g₀.natDegree + h₀.natDegree)
    (hcop : IsCoprime (g₀.map (Int.castRingHom (ZMod p)))
      (h₀.map (Int.castRingHom (ZMod p))))
    (hfh : ∃ e : Polynomial ℤ, f - g₀ * h₀ = C (p : ℤ) * e)
    (hirr : Irreducible (g₀.map (Int.castRingHom (ZMod p)))) :
    ∃ Glim : Polynomial (PadicInt p), Glim.Monic ∧ Glim.natDegree = g₀.natDegree ∧
      Glim.map padicRed = g₀.map (Int.castRingHom (ZMod p)) ∧ Irreducible Glim ∧
      ∀ Glim' : Polynomial (PadicInt p), Glim'.Monic → Glim'.natDegree = g₀.natDegree →
        Glim'.map padicRed = g₀.map (Int.castRingHom (ZMod p)) →
        (∃ Hlim' : Polynomial (PadicInt p), Hlim'.Monic ∧
          Hlim'.natDegree = h₀.natDegree ∧
          Hlim'.map padicRed = h₀.map (Int.castRingHom (ZMod p)) ∧
          Glim' * Hlim' = f.map (Int.castRingHom (PadicInt p))) →
        Glim' = Glim := by
  obtain ⟨G, H, Glim, Hlim, hGH, hcompatG, hcompatH, hGmonic, hHmonic, hGnat, hHnat,
    hGred, hHred, hprod, hGirr, hconvG, hconvH⟩ :=
    padic_limit hp hf hg₀ hh₀ hdeg hcop hfh hirr
  refine ⟨Glim, hGmonic, hGnat, hGred, hGirr, ?_⟩
  intro Glim' hG'mon hG'nat hG'red ⟨Hlim', hH'mon, hH'nat, hH'red, hprod'⟩
  apply Polynomial.ext
  intro i
  have hbound : ∀ n : ℕ, 1 ≤ n →
      (p : PadicInt p) ^ n ∣ Glim'.coeff i - ((G n).coeff i : PadicInt p) := by
    intro n hn
    obtain ⟨hgmon, hhmon, hgnat, hhnat, hdiv, hga, hgb, _hirrG, huniq⟩ := hGH n hn
    have hpn : 1 < p ^ n := by
      calc 1 < p ^ 1 := by rw [pow_one]; exact hp.one_lt
        _ ≤ p ^ n := Nat.pow_le_pow_right hp.pos hn
    haveI : Fact (1 < p ^ n) := ⟨hpn⟩
    have h'dvd' : Glim'.map (PadicInt.toZModPow n) ∣
        f.map (Int.castRingHom (ZMod (p ^ n))) := by
      refine ⟨Hlim'.map (PadicInt.toZModPow n), ?_⟩
      have hcomp2 : (PadicInt.toZModPow n).comp (Int.castRingHom (PadicInt p)) =
          Int.castRingHom (ZMod (p ^ n)) := by
        ext x
        simp
      have e1 : (f.map (Int.castRingHom (PadicInt p))).map (PadicInt.toZModPow n) =
          (Glim' * Hlim').map (PadicInt.toZModPow n) := by rw [hprod']
      rw [Polynomial.map_mul] at e1
      have e2 : (f.map (Int.castRingHom (PadicInt p))).map (PadicInt.toZModPow n) =
          f.map (Int.castRingHom (ZMod (p ^ n))) := by
        rw [Polynomial.map_map, hcomp2]
      rw [e2] at e1
      exact e1
    have h'red' : (Glim'.map (PadicInt.toZModPow n)).map (zmodPowRed hp hn) =
        g₀.map (Int.castRingHom (ZMod p)) := by
      rw [Polynomial.map_map, red_comp_toZModPow hp hn, hG'red]
    have hpoly : Glim'.map (PadicInt.toZModPow n) =
        (G n).map (Int.castRingHom (ZMod (p ^ n))) :=
      finite_lift_unique hp hf hg₀ hh₀ hdeg hcop hfh hn
        ⟨hgmon, hhmon, hgnat, hhnat, hdiv, hga, hgb, huniq⟩
        (Glim'.map (PadicInt.toZModPow n)) (hG'mon.map _)
        (by rw [hG'mon.natDegree_map, hG'nat]) h'dvd' h'red'
    have hcoeff := congrArg (fun q : Polynomial (ZMod (p ^ n)) => q.coeff i) hpoly
    rw [coeff_map, coeff_map] at hcoeff
    have hker : PadicInt.toZModPow n
        (Glim'.coeff i - ((G n).coeff i : PadicInt p)) = 0 := by
      rw [map_sub]
      have e2 : PadicInt.toZModPow n (((G n).coeff i : ℤ) : PadicInt p) =
          ((G n).coeff i : ZMod (p ^ n)) := by
        rw [map_intCast]
      rw [e2]
      exact sub_eq_zero.mpr hcoeff
    have hmem : Glim'.coeff i - ((G n).coeff i : PadicInt p) ∈
        RingHom.ker (PadicInt.toZModPow n) := hker
    rw [PadicInt.ker_toZModPow] at hmem
    exact Ideal.mem_span_singleton.mp hmem
  have hconv' : ∀ n : ℕ, 1 ≤ n →
      ‖((G n).coeff i : PadicInt p) - Glim'.coeff i‖ ≤ (p : ℝ) ^ (-(n : ℤ)) := by
    intro n hn
    rw [norm_sub_rev]
    exact norm_le_pow_of_dvd (hbound n hn)
  have hpow_tendsto : Tendsto (fun n : ℕ => (p : ℝ) ^ (-(n : ℤ))) atTop (𝓝 0) := by
    have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
    have h1 : Tendsto (fun n : ℕ => ((p : ℝ)⁻¹) ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr (Nat.cast_nonneg p))
        (inv_lt_one_of_one_lt₀ hp1)
    have h2 : (fun n : ℕ => (p : ℝ) ^ (-(n : ℤ))) = (fun n : ℕ => ((p : ℝ)⁻¹) ^ n) := by
      funext n
      rw [zpow_neg, zpow_natCast, inv_pow]
    rw [h2]
    exact h1
  have hlim : Tendsto (fun n => ((G n).coeff i : PadicInt p)) atTop
      (𝓝 (Glim'.coeff i)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N₀, hN₀⟩ :=
      Filter.eventually_atTop.mp (hpow_tendsto.eventually (Iio_mem_nhds hε))
    refine ⟨max N₀ 1, fun n hn => ?_⟩
    have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
    rw [dist_eq_norm]
    exact lt_of_le_of_lt (hconv' n hn1) (hN₀ n (le_trans (le_max_left _ _) hn))
  exact tendsto_nhds_unique hlim (hconvG i)


-- Part 2: ideals of finite products and CRT, new in W145
-- single arithmetic for coordinate functions
theorem single_mul_single {ι : Type*} [DecidableEq ι] {S : ι → Type*}
    [∀ i, CommRing (S i)] (i : ι) (a b : S i) :
    Pi.single i a * Pi.single i b = Pi.single i (a * b) := by
  funext j
  by_cases h : j = i
  · subst h
    simp [Pi.single_eq_same]
  · simp [Pi.single_eq_of_ne h]

theorem single_mul_single_ne {ι : Type*} [DecidableEq ι] {S : ι → Type*}
    [∀ i, CommRing (S i)] {i j : ι} (hij : i ≠ j) (a : S i) (b : S j) :
    Pi.single i a * Pi.single j b = 0 := by
  funext k
  by_cases h : k = i
  · subst h
    simp [Pi.single_eq_of_ne hij]
  · simp [Pi.single_eq_of_ne h]

theorem mul_single_one {ι : Type*} [DecidableEq ι] {S : ι → Type*}
    [∀ i, CommRing (S i)] (x : ∀ i, S i) (i : ι) :
    x * Pi.single i 1 = Pi.single i (x i) := by
  funext j
  by_cases h : j = i
  · subst h
    simp [Pi.single_eq_same]
  · simp [Pi.single_eq_of_ne h]

theorem single_one_pow_succ {ι : Type*} [DecidableEq ι] {S : ι → Type*}
    [∀ i, CommRing (S i)] (i : ι) (n : ℕ) :
    (Pi.single i (1 : S i)) ^ (n + 1) = Pi.single i 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih, single_mul_single]
    simp

theorem sum_single_eq {ι : Type*} [Fintype ι] [DecidableEq ι] {S : ι → Type*}
    [∀ i, CommRing (S i)] (x : ∀ i, S i) :
    ∑ i, Pi.single i (x i) = x := by
  funext j
  simp only [Finset.sum_apply]
  rw [Finset.sum_eq_single j]
  · simp [Pi.single_eq_same]
  · intro i _ hij
    simp [Pi.single_eq_of_ne (Ne.symm hij)]
  · simp

-- every ideal of a finite product is the product of its coordinate ideals
theorem pi_ideal_eq {ι : Type*} [Fintype ι] [DecidableEq ι] {S : ι → Type*}
    [∀ i, CommRing (S i)] (P : Ideal (∀ i, S i)) :
    P = Ideal.pi (fun i => P.map (Pi.evalRingHom S i)) := by
  apply le_antisymm
  · intro x hx
    rw [Ideal.mem_pi]
    intro i
    exact Ideal.mem_map_of_mem _ hx
  · intro x hx
    rw [Ideal.mem_pi] at hx
    have hsum : x = ∑ i, Pi.single i (x i) := (sum_single_eq x).symm
    rw [hsum]
    apply Ideal.sum_mem
    intro i _
    obtain ⟨y, hyP, hy⟩ := (Ideal.mem_map_iff_of_surjective (Pi.evalRingHom S i)
      (by
        intro z
        exact ⟨Pi.single i z, by simp⟩)).mp (hx i)
    have hupd : Pi.single i (x i) = y * Pi.single i 1 := by
      have hyi : y i = x i := hy
      rw [mul_single_one, ← hyi]
    rw [hupd]
    exact P.mul_mem_right _ hyP

-- prime ideals of a finite product
theorem isPrime_pi_iff {ι : Type*} [Fintype ι] [DecidableEq ι] {S : ι → Type*}
    [∀ i, CommRing (S i)] (I : ∀ i, Ideal (S i)) :
    (Ideal.pi I).IsPrime ↔ ∃ i, (I i).IsPrime ∧ ∀ j, j ≠ i → I j = ⊤ := by
  constructor
  · intro hP
    have hprop : ∀ i j, i ≠ j → I i = ⊤ ∨ I j = ⊤ := by
      intro i j hij
      by_contra hcon
      have hi : I i ≠ ⊤ := fun h => hcon (Or.inl h)
      have hj : I j ≠ ⊤ := fun h => hcon (Or.inr h)
      have h0 : Pi.single i (1 : S i) * Pi.single j (1 : S j)
          ∈ Ideal.pi I := by
        rw [single_mul_single_ne hij]
        exact Ideal.zero_mem _
      obtain h1 | h1 := hP.mem_or_mem h0
      · rw [Ideal.mem_pi] at h1
        have h2 := h1 i
        rw [Pi.single_eq_same] at h2
        exact hi ((Ideal.eq_top_iff_one _).mpr h2)
      · rw [Ideal.mem_pi] at h1
        have h2 := h1 j
        rw [Pi.single_eq_same] at h2
        exact hj ((Ideal.eq_top_iff_one _).mpr h2)
    have hex : ∃ i, I i ≠ ⊤ := by
      by_contra hcon
      have hcon' : ∀ i, I i = ⊤ := by
        intro i
        by_contra hi
        exact hcon ⟨i, hi⟩
      apply hP.ne_top
      apply eq_top_iff.mpr
      intro x _
      rw [Ideal.mem_pi]
      intro i
      rw [hcon' i]
      exact Submodule.mem_top
    obtain ⟨i, hi⟩ := hex
    refine ⟨i, ⟨hi, ?_⟩, ?_⟩
    · intro a b hab
      have hmem : Pi.single i a * Pi.single i b ∈ Ideal.pi I := by
        rw [Ideal.mem_pi, single_mul_single]
        intro k
        by_cases hk : k = i
        · subst hk
          rw [Pi.single_eq_same]
          exact hab
        · rw [Pi.single_eq_of_ne hk]
          exact Ideal.zero_mem _
      obtain h1 | h1 := hP.mem_or_mem hmem
      · rw [Ideal.mem_pi] at h1
        have h2 := h1 i
        rw [Pi.single_eq_same] at h2
        exact Or.inl h2
      · rw [Ideal.mem_pi] at h1
        have h2 := h1 i
        rw [Pi.single_eq_same] at h2
        exact Or.inr h2
    · intro j hji
      by_contra hj
      exact hj ((hprop j i hji).resolve_right hi)
  · rintro ⟨i, hi, htop⟩
    refine ⟨?_, ?_⟩
    · intro htop'
      apply hi.ne_top
      apply (Ideal.eq_top_iff_one _).mpr
      have hmem : Pi.single i (1 : S i) ∈ Ideal.pi I := by
        rw [htop']
        exact Submodule.mem_top
      rw [Ideal.mem_pi] at hmem
      have h2 := hmem i
      rwa [Pi.single_eq_same] at h2
    · intro x y hxy
      rw [Ideal.mem_pi] at hxy ⊢
      have h2 := hxy i
      simp only [Pi.mul_apply] at h2
      obtain h3 | h3 := hi.mem_or_mem h2
      · left
        intro k
        by_cases hk : k = i
        · subst hk
          exact h3
        · rw [htop k hk]
          exact Submodule.mem_top
      · right
        intro k
        by_cases hk : k = i
        · subst hk
          exact h3
        · rw [htop k hk]
          exact Submodule.mem_top

-- pointwise value of a power of a coordinate function
theorem single_pow_apply {ι : Type*} [DecidableEq ι] {S : ι → Type*}
    [∀ i, CommRing (S i)] (i : ι) (b : S i) (n : ℕ) :
    ((Pi.single i b) ^ n) i = b ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Pi.mul_apply, ih, Pi.single_eq_same, pow_succ]

-- primary ideals of a finite product
theorem isPrimary_pi_iff {ι : Type*} [Fintype ι] [DecidableEq ι] {S : ι → Type*}
    [∀ i, CommRing (S i)] (I : ∀ i, Ideal (S i)) :
    (Ideal.pi I).IsPrimary ↔ ∃ i, (I i).IsPrimary ∧ ∀ j, j ≠ i → I j = ⊤ := by
  constructor
  · intro hP
    rw [Ideal.isPrimary_iff] at hP
    obtain ⟨hne, hmem⟩ := hP
    have hprop : ∀ i j, i ≠ j → I i = ⊤ ∨ I j = ⊤ := by
      intro i j hij
      by_contra hcon
      have hi : I i ≠ ⊤ := fun h => hcon (Or.inl h)
      have hj : I j ≠ ⊤ := fun h => hcon (Or.inr h)
      have h0 : Pi.single i (1 : S i) * Pi.single j (1 : S j) ∈ Ideal.pi I := by
        rw [single_mul_single_ne hij]
        exact Ideal.zero_mem _
      obtain h1 | h1 := hmem h0
      · rw [Ideal.mem_pi] at h1
        have h2 := h1 i
        rw [Pi.single_eq_same] at h2
        exact hi ((Ideal.eq_top_iff_one _).mpr h2)
      · obtain ⟨n, hn⟩ := Ideal.mem_radical_iff.mp h1
        rcases n with _ | n
        · have hn1 : (1 : ∀ i, S i) ∈ Ideal.pi I := by
            simpa using hn
          exact hne ((Ideal.eq_top_iff_one _).mpr hn1)
        · have h2 : (Pi.single j (1 : S j)) ^ (n + 1) ∈ Ideal.pi I := hn
          rw [single_one_pow_succ] at h2
          rw [Ideal.mem_pi] at h2
          have h3 := h2 j
          rw [Pi.single_eq_same] at h3
          exact hj ((Ideal.eq_top_iff_one _).mpr h3)
    have hex : ∃ i, I i ≠ ⊤ := by
      by_contra hcon
      have hcon' : ∀ i, I i = ⊤ := by
        intro i
        by_contra hi
        exact hcon ⟨i, hi⟩
      apply hne
      apply eq_top_iff.mpr
      intro x _
      rw [Ideal.mem_pi]
      intro i
      rw [hcon' i]
      exact Submodule.mem_top
    obtain ⟨i, hi⟩ := hex
    refine ⟨i, ?_, ?_⟩
    · rw [Ideal.isPrimary_iff]
      refine ⟨hi, ?_⟩
      intro a b hab
      have hmem2 : Pi.single i a * Pi.single i b ∈ Ideal.pi I := by
        rw [Ideal.mem_pi, single_mul_single]
        intro k
        by_cases hk : k = i
        · subst hk
          rw [Pi.single_eq_same]
          exact hab
        · rw [Pi.single_eq_of_ne hk]
          exact Ideal.zero_mem _
      obtain h1 | h1 := hmem hmem2
      · rw [Ideal.mem_pi] at h1
        have h2 := h1 i
        rw [Pi.single_eq_same] at h2
        exact Or.inl h2
      · obtain ⟨n, hn⟩ := Ideal.mem_radical_iff.mp h1
        have h2 : ((Pi.single i b) ^ n) i ∈ I i := by
          have := hn
          rw [Ideal.mem_pi] at this
          exact this i
        rw [single_pow_apply] at h2
        exact Or.inr (Ideal.mem_radical_iff.mpr ⟨n, h2⟩)
    · intro j hji
      by_contra hj
      exact hj ((hprop j i hji).resolve_right hi)
  · rintro ⟨i, hi, htop⟩
    rw [Ideal.isPrimary_iff] at hi ⊢
    obtain ⟨hine, himem⟩ := hi
    refine ⟨?_, ?_⟩
    · intro htop'
      apply hine
      apply (Ideal.eq_top_iff_one _).mpr
      have hmem : Pi.single i (1 : S i) ∈ Ideal.pi I := by
        rw [htop']
        exact Submodule.mem_top
      rw [Ideal.mem_pi] at hmem
      have h2 := hmem i
      rwa [Pi.single_eq_same] at h2
    · intro x y hxy
      rw [Ideal.mem_pi] at hxy
      have h2 := hxy i
      simp only [Pi.mul_apply] at h2
      obtain h3 | h3 := himem h2
      · left
        rw [Ideal.mem_pi]
        intro k
        by_cases hk : k = i
        · subst hk
          exact h3
        · rw [htop k hk]
          exact Submodule.mem_top
      · right
        obtain ⟨n, hn⟩ := Ideal.mem_radical_iff.mp h3
        apply Ideal.mem_radical_iff.mpr
        refine ⟨n, ?_⟩
        rw [Ideal.mem_pi]
        intro k
        by_cases hk : k = i
        · subst hk
          rw [Pi.pow_apply]
          exact hn
        · rw [htop k hk]
          exact Submodule.mem_top

-- coprimality of singleton ideals is coprimality of the generators
theorem isCoprime_span_singleton {R : Type*} [CommRing R] {x y : R} :
    IsCoprime (Ideal.span {x}) (Ideal.span {y}) ↔ IsCoprime x y := by
  rw [Ideal.isCoprime_iff_sup_eq, Ideal.sup_eq_top_iff_isCoprime]

-- infimum of pairwise coprime singleton ideals is the span of the product
theorem biInf_span_singleton_eq_span_prod {ι : Type*} [DecidableEq ι]
    {R : Type*} [CommRing R] (h : ι → R) (s : Finset ι)
    (hcop : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → IsCoprime (h i) (h j)) :
    ⨅ i ∈ s, Ideal.span {h i} = Ideal.span {∏ i ∈ s, h i} := by
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.iInf_insert, Finset.prod_insert ha]
    have hcop_s : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → IsCoprime (h i) (h j) := by
      intro i hi j hj hij
      exact hcop i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij
    rw [ih hcop_s]
    have hcop_a : IsCoprime (Ideal.span {h a}) (Ideal.span {∏ i ∈ s, h i}) := by
      rw [isCoprime_span_singleton]
      apply IsCoprime.prod_right
      intro i hi
      exact hcop a (Finset.mem_insert_self a s) i (Finset.mem_insert_of_mem hi)
        (fun heq => ha (heq ▸ hi))
    rw [← Ideal.mul_eq_inf_of_isCoprime hcop_a]
    exact Ideal.span_singleton_mul_span_singleton _ _

theorem iInf_span_singleton_eq_span_prod {ι : Type*} [Fintype ι] [DecidableEq ι]
    {R : Type*} [CommRing R] (h : ι → R)
    (hcop : Pairwise (Function.onFun IsCoprime h)) :
    ⨅ i, Ideal.span {h i} = Ideal.span {∏ i, h i} := by
  have h1 : (⨅ i, Ideal.span {h i}) = ⨅ i ∈ Finset.univ, Ideal.span {h i} := by simp
  have h2 : (∏ i, h i) = ∏ i ∈ Finset.univ, h i := by simp
  rw [h1, h2]
  apply biInf_span_singleton_eq_span_prod
  intro i _ j _ hij
  exact hcop hij

-- CRT equivalence for a quotient by an infimum of pairwise coprime ideals
noncomputable def crt_equiv_of_iInf {ι : Type*} [Fintype ι] [DecidableEq ι]
    {R : Type*} [CommRing R] (f : ι → Ideal R) (I : Ideal R)
    (hf : Pairwise (Function.onFun IsCoprime f)) (hI : ⨅ i, f i = I) :
    R ⧸ I ≃+* (∀ i, R ⧸ f i) :=
  (Ideal.quotientEquiv I (⨅ i, f i) (RingEquiv.refl R) (by simp [hI])).trans
    (Ideal.quotientInfRingEquivPiQuotient f hf)

theorem quotientInfRingEquivPiQuotient_mk {ι : Type*} [Fintype ι] [DecidableEq ι]
    {R : Type*} [CommRing R] (f : ι → Ideal R)
    (hf : Pairwise (Function.onFun IsCoprime f)) (x : R) (i : ι) :
    Ideal.quotientInfRingEquivPiQuotient f hf (Ideal.Quotient.mk _ x) i =
      Ideal.Quotient.mk (f i) x := by
  rfl

theorem crt_equiv_mk {ι : Type*} [Fintype ι] [DecidableEq ι]
    {R : Type*} [CommRing R] (f : ι → Ideal R) (I : Ideal R)
    (hf : Pairwise (Function.onFun IsCoprime f)) (hI : ⨅ i, f i = I) (x : R) (i : ι) :
    crt_equiv_of_iInf f I hf hI (Ideal.Quotient.mk I x) i =
      Ideal.Quotient.mk (f i) x := by
  simp [crt_equiv_of_iInf, Ideal.quotientEquiv_mk,
    quotientInfRingEquivPiQuotient_mk]


-- Part 3: the Galois ring, new in W145
abbrev GalR {p a : ℕ} (h : Polynomial (ZMod (p ^ a))) : Type :=
  Polynomial (ZMod (p ^ a)) ⧸ Ideal.span {h}

-- the reduction map sends a coefficient to its value mod p
theorem castHom_val {p a : ℕ} (hp : p.Prime) (ha : 1 ≤ a) (c : ZMod (p ^ a)) :
    (zmodPowRed hp ha) c = ((c.val : ℕ) : ZMod p) := by
  haveI : NeZero (p ^ a) := ⟨pow_ne_zero a hp.ne_zero⟩
  have h1 : (zmodPowRed hp ha) c = c.cast := ZMod.castHom_apply c
  rw [h1]
  exact (ZMod.natCast_val c).symm

theorem castHom_eq_zero_iff_dvd {p a : ℕ} (hp : p.Prime) (ha : 1 ≤ a)
    (c : ZMod (p ^ a)) :
    (zmodPowRed hp ha) c = 0 ↔ (p : ZMod (p ^ a)) ∣ c := by
  constructor
  · intro h0
    have h1 : ((c.val : ℕ) : ZMod p) = 0 := by
      rwa [castHom_val hp ha] at h0
    have hdvd : p ∣ c.val := (CharP.cast_eq_zero_iff (ZMod p) p c.val).mp h1
    obtain ⟨d, hd⟩ := hdvd
    haveI : NeZero (p ^ a) := ⟨pow_ne_zero a hp.ne_zero⟩
    refine ⟨((d : ℕ) : ZMod (p ^ a)), ?_⟩
    have hc : c = ((c.val : ℕ) : ZMod (p ^ a)) := by
      have h1 := ZMod.natCast_val (R := ZMod (p ^ a)) c
      rw [ZMod.cast_id] at h1
      exact h1.symm
    rw [hc, hd, Nat.cast_mul]
  · intro h
    obtain ⟨d, rfl⟩ := h
    rw [map_mul]
    have hp0 : (zmodPowRed hp ha) (p : ZMod (p ^ a)) = 0 := by
      simp [zmodPowRed]
    rw [hp0, zero_mul]

-- coefficientwise lift of a polynomial over ZMod p to ZMod (p^a)
theorem exists_poly_lift_zmodPow {p a : ℕ} (hp : p.Prime) (ha : 1 ≤ a)
    (q : Polynomial (ZMod p)) :
    ∃ b : Polynomial (ZMod (p ^ a)), b.map (zmodPowRed hp ha) = q ∧
      b.natDegree ≤ q.natDegree := by
  haveI : NeZero p := ⟨hp.ne_zero⟩
  have hcoeff : ∀ i : ℕ, (zmodPowRed hp ha) ((q.coeff i).val : ZMod (p ^ a)) =
      q.coeff i := by
    intro i
    have h1 : (zmodPowRed hp ha) (((q.coeff i).val : ℕ) : ZMod (p ^ a)) =
        (((q.coeff i).val : ℕ) : ZMod p) := map_natCast _ _
    rw [h1]
    have h2 := ZMod.natCast_val (R := ZMod p) (q.coeff i)
    rw [ZMod.cast_id] at h2
    exact h2
  set s : Polynomial (ZMod (p ^ a)) :=
    ∑ i ∈ Finset.range (q.natDegree + 1),
      C ((q.coeff i).val : ZMod (p ^ a)) * X ^ i with hs
  have hnat : s.natDegree ≤ q.natDegree := by
    rw [hs]
    apply natDegree_sum_le_of_forall_le
    intro i hi
    apply le_trans (natDegree_C_mul_X_pow_le _ _)
    simp only [Finset.mem_range] at hi
    omega
  have hmap : s.map (zmodPowRed hp ha) = q := by
    have h1 : (∑ i ∈ Finset.range (q.natDegree + 1),
          C ((q.coeff i).val : ZMod (p ^ a)) * X ^ i).map (zmodPowRed hp ha) =
        ∑ i ∈ Finset.range (q.natDegree + 1), C (q.coeff i) * X ^ i := by
      rw [Polynomial.map_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
        hcoeff i]
    rw [hs, h1, ← as_sum_range_C_mul_X_pow q]
  exact ⟨s, hmap, hnat⟩

-- a polynomial reducing to zero mod p is a multiple of the constant p
theorem exists_C_mul_of_map_eq_zero {p a : ℕ} (hp : p.Prime) (ha : 1 ≤ a)
    {f : Polynomial (ZMod (p ^ a))} (h : f.map (zmodPowRed hp ha) = 0) :
    ∃ e : Polynomial (ZMod (p ^ a)), f = C (p : ZMod (p ^ a)) * e := by
  obtain ⟨e, he⟩ := (C_dvd_iff_dvd_coeff (p : ZMod (p ^ a)) f).mpr (fun i => by
    have hi : (zmodPowRed hp ha) (f.coeff i) = 0 := by
      have h1 := congrArg (fun q => q.coeff i) h
      rwa [coeff_map] at h1
    exact (castHom_eq_zero_iff_dvd hp ha _).mp hi)
  exact ⟨e, he⟩

-- p is nilpotent in the Galois ring
theorem mk_C_p_pow_eq_zero {p a : ℕ} (hp : p.Prime) (ha : 1 ≤ a)
    {h : Polynomial (ZMod (p ^ a))} :
    (Ideal.Quotient.mk (Ideal.span {h}) (C (p : ZMod (p ^ a)))) ^ a = 0 := by
  have hz : (p : ZMod (p ^ a)) ^ a = 0 := by
    rw [← Nat.cast_pow]
    exact ZMod.natCast_self (p ^ a)
  have e1 : (Ideal.Quotient.mk (Ideal.span {h}) (C (p : ZMod (p ^ a)))) ^ a =
      Ideal.Quotient.mk (Ideal.span {h}) ((C (p : ZMod (p ^ a))) ^ a) :=
    (map_pow _ _ _).symm
  have e2 : (C (p : ZMod (p ^ a))) ^ a = C ((p : ZMod (p ^ a)) ^ a) :=
    (map_pow (C : ZMod (p ^ a) →+* Polynomial (ZMod (p ^ a))) _ _).symm
  rw [e1, e2, hz, map_zero, map_zero]

theorem isUnit_one_add_mk_C_p_mul {p a : ℕ} (hp : p.Prime) (ha : 1 ≤ a)
    {h : Polynomial (ZMod (p ^ a))} (e : GalR h) :
    IsUnit (1 + Ideal.Quotient.mk (Ideal.span {h}) (C (p : ZMod (p ^ a))) * e) := by
  have hnil : IsNilpotent
      (Ideal.Quotient.mk (Ideal.span {h}) (C (p : ZMod (p ^ a))) * e) :=
    ⟨a, by rw [mul_pow, mk_C_p_pow_eq_zero hp ha, zero_mul]⟩
  have h2 := hnil.isUnit_add_one
  rwa [add_comm] at h2

-- a lift whose reduction is not divisible by the reduced factor is a unit
theorem isUnit_mk_of_not_dvd_red {p a : ℕ} (hp : p.Prime) (ha : 1 ≤ a)
    {h f : Polynomial (ZMod (p ^ a))} (hmon : h.Monic)
    (hirr : Irreducible (h.map (zmodPowRed hp ha)))
    (hndvd : ¬ (h.map (zmodPowRed hp ha)) ∣ (f.map (zmodPowRed hp ha))) :
    IsUnit (Ideal.Quotient.mk (Ideal.span {h}) f) := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hcop : IsCoprime (f.map (zmodPowRed hp ha)) (h.map (zmodPowRed hp ha)) :=
    ((hirr.coprime_iff_not_dvd).mpr hndvd).symm
  obtain ⟨u0, v0, huv⟩ := hcop
  obtain ⟨u, hu, -⟩ := exists_poly_lift_zmodPow hp ha u0
  obtain ⟨v, hv, -⟩ := exists_poly_lift_zmodPow hp ha v0
  have hmap : (u * f + v * h).map (zmodPowRed hp ha) = 1 := by
    rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, hu, hv]
    exact huv
  have hsub : (u * f + v * h - 1).map (zmodPowRed hp ha) = 0 := by
    rw [Polynomial.map_sub, hmap, Polynomial.map_one, sub_self]
  obtain ⟨e, he⟩ := exists_C_mul_of_map_eq_zero hp ha hsub
  have hmk : Ideal.Quotient.mk (Ideal.span {h}) u *
        Ideal.Quotient.mk (Ideal.span {h}) f =
      1 + Ideal.Quotient.mk (Ideal.span {h}) (C (p : ZMod (p ^ a))) *
        Ideal.Quotient.mk (Ideal.span {h}) e := by
    have h1 : Ideal.Quotient.mk (Ideal.span {h}) (u * f + v * h) =
        Ideal.Quotient.mk (Ideal.span {h}) (1 + C (p : ZMod (p ^ a)) * e) := by
      congr 1
      linear_combination he
    rw [map_add, map_mul, map_mul, map_add, map_mul] at h1
    have h2 : Ideal.Quotient.mk (Ideal.span {h}) h = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self h)
    rw [h2, mul_zero, add_zero] at h1
    exact h1
  have hu2 : IsUnit (Ideal.Quotient.mk (Ideal.span {h}) u *
      Ideal.Quotient.mk (Ideal.span {h}) f) := by
    rw [hmk]
    exact isUnit_one_add_mk_C_p_mul hp ha _
  exact isUnit_of_mul_isUnit_right hu2

-- a non-unit reduces to a multiple of the reduced factor
theorem dvd_red_of_not_isUnit {p a : ℕ} (hp : p.Prime) (ha : 1 ≤ a)
    {h f : Polynomial (ZMod (p ^ a))} (hmon : h.Monic)
    (hirr : Irreducible (h.map (zmodPowRed hp ha)))
    (hnot : ¬ IsUnit (Ideal.Quotient.mk (Ideal.span {h}) f)) :
    (h.map (zmodPowRed hp ha)) ∣ (f.map (zmodPowRed hp ha)) := by
  by_contra hndvd
  exact hnot (isUnit_mk_of_not_dvd_red hp ha hmon hirr hndvd)

-- a non-unit lies in the ideal generated by p
theorem mem_span_C_p_of_not_isUnit {p a : ℕ} (hp : p.Prime) (ha : 1 ≤ a)
    {h f : Polynomial (ZMod (p ^ a))} (hmon : h.Monic)
    (hirr : Irreducible (h.map (zmodPowRed hp ha)))
    (hnot : ¬ IsUnit (Ideal.Quotient.mk (Ideal.span {h}) f)) :
    Ideal.Quotient.mk (Ideal.span {h}) f ∈
      Ideal.span {Ideal.Quotient.mk (Ideal.span {h}) (C (p : ZMod (p ^ a)))} := by
  obtain ⟨qbar, hqbar⟩ := dvd_red_of_not_isUnit hp ha hmon hirr hnot
  obtain ⟨q, hq, -⟩ := exists_poly_lift_zmodPow hp ha qbar
  have h0 : (f - h * q).map (zmodPowRed hp ha) = 0 := by
    rw [Polynomial.map_sub, Polynomial.map_mul, hq, hqbar, sub_self]
  obtain ⟨e, he⟩ := exists_C_mul_of_map_eq_zero hp ha h0
  have hfq : f = C (p : ZMod (p ^ a)) * e + h * q := sub_eq_iff_eq_add.mp he
  have h1 : Ideal.Quotient.mk (Ideal.span {h}) (h * q) = 0 := by
    rw [map_mul, Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self h),
      zero_mul]
  have h2 : Ideal.Quotient.mk (Ideal.span {h}) f =
      Ideal.Quotient.mk (Ideal.span {h}) (C (p : ZMod (p ^ a))) *
        Ideal.Quotient.mk (Ideal.span {h}) e := by
    have h3 := congrArg (Ideal.Quotient.mk (Ideal.span {h})) hfq
    rw [map_add, map_mul, h1, add_zero] at h3
    exact h3
  rw [h2]
  exact Ideal.mem_span_singleton.mpr ⟨Ideal.Quotient.mk (Ideal.span {h}) e, rfl⟩

-- the Galois ring is nontrivial when the reduced factor is irreducible
theorem one_ne_zero_gal {p a : ℕ} (hp : p.Prime) (ha : 1 ≤ a)
    {h : Polynomial (ZMod (p ^ a))} (hmon : h.Monic)
    (hirr : Irreducible (h.map (zmodPowRed hp ha))) :
    (1 : GalR h) ≠ 0 := by
  intro h10
  have hmem : (1 : Polynomial (ZMod (p ^ a))) ∈ Ideal.span {h} := by
    have h10' : Ideal.Quotient.mk (Ideal.span {h})
        (1 : Polynomial (ZMod (p ^ a))) = 0 := by
      simpa using h10
    exact (Ideal.Quotient.eq_zero_iff_mem).mp h10'
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp hmem
  have hunit : IsUnit h := by
    refine ⟨⟨h, c, hc.symm, ?_⟩, rfl⟩
    rw [mul_comm]
    exact hc.symm
  obtain ⟨u, hu⟩ := hunit
  have hmap : IsUnit (h.map (zmodPowRed hp ha)) := by
    refine ⟨u.map (Polynomial.mapRingHom (zmodPowRed hp ha)), ?_⟩
    simp [hu]
  exact hirr.not_isUnit hmap

-- the only prime ideal of a Galois ring is the one generated by p
theorem eq_span_mk_C_p_of_isPrime {p a : ℕ} (hp : p.Prime) (ha : 1 ≤ a)
    {h : Polynomial (ZMod (p ^ a))} (hmon : h.Monic)
    (hirr : Irreducible (h.map (zmodPowRed hp ha)))
    {P : Ideal (GalR h)} (hP : P.IsPrime) :
    P = Ideal.span {Ideal.Quotient.mk (Ideal.span {h}) (C (p : ZMod (p ^ a)))} := by
  apply le_antisymm
  · intro x hx
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
    by_contra hmem
    have hunit : IsUnit (Ideal.Quotient.mk (Ideal.span {h}) f) := by
      by_contra hnot
      exact hmem (mem_span_C_p_of_not_isUnit hp ha hmon hirr hnot)
    obtain ⟨u, hu⟩ := hunit
    have h1 : (1 : GalR h) ∈ P := by
      have h2 : (↑u⁻¹ : GalR h) * Ideal.Quotient.mk (Ideal.span {h}) f ∈ P :=
        P.mul_mem_left _ hx
      rw [← hu] at h2
      simpa using h2
    exact hP.ne_top ((Ideal.eq_top_iff_one _).mpr h1)
  · rw [Ideal.span_singleton_le_iff_mem]
    have h0 : (Ideal.Quotient.mk (Ideal.span {h}) (C (p : ZMod (p ^ a)))) ^ a ∈ P := by
      rw [mk_C_p_pow_eq_zero hp ha]
      exact Ideal.zero_mem _
    exact (hP.pow_mem_iff_mem a (by omega : 0 < a)).mp h0

-- one step of the chain classification of ideals
theorem step_span_pow {p a : ℕ} (hp : p.Prime) (ha : 1 ≤ a)
    {h : Polynomial (ZMod (p ^ a))} (hmon : h.Monic)
    (hirr : Irreducible (h.map (zmodPowRed hp ha)))
    {I : Ideal (GalR h)} {k : ℕ}
    (hI : ∀ x ∈ I, x ∈ Ideal.span
      {(Ideal.Quotient.mk (Ideal.span {h}) (C (p : ZMod (p ^ a)))) ^ k}) :
    I = Ideal.span
        {(Ideal.Quotient.mk (Ideal.span {h}) (C (p : ZMod (p ^ a)))) ^ k} ∨
      ∀ x ∈ I, x ∈ Ideal.span
        {(Ideal.Quotient.mk (Ideal.span {h}) (C (p : ZMod (p ^ a)))) ^ (k + 1)} := by
  by_cases hcase : ∀ x ∈ I, x ∈ Ideal.span
      {(Ideal.Quotient.mk (Ideal.span {h}) (C (p : ZMod (p ^ a)))) ^ (k + 1)}
  · exact Or.inr hcase
  · obtain ⟨y, hy⟩ := not_forall.mp hcase
    rw [not_imp] at hy
    obtain ⟨hyI, hynot⟩ := hy
    obtain ⟨z, hz⟩ := Ideal.mem_span_singleton.mp (hI y hyI)
    by_cases hunit : IsUnit z
    · left
      have hmem : (Ideal.Quotient.mk (Ideal.span {h})
          (C (p : ZMod (p ^ a)))) ^ k ∈ I := by
        obtain ⟨u, hu⟩ := hunit
        have hEq : (Ideal.Quotient.mk (Ideal.span {h})
            (C (p : ZMod (p ^ a)))) ^ k = y * (↑u⁻¹ : GalR h) := by
          rw [hz, ← hu, mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one,
            mul_one]
        rw [hEq]
        exact I.mul_mem_right _ hyI
      apply le_antisymm
      · intro x hx
        exact hI x hx
      · rw [Ideal.span_singleton_le_iff_mem]
        exact hmem
    · exfalso
      obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective z
      have hzmem := mem_span_C_p_of_not_isUnit hp ha hmon hirr hunit
      rw [Ideal.mem_span_singleton] at hzmem
      obtain ⟨w, hw⟩ := hzmem
      apply hynot
      rw [Ideal.mem_span_singleton]
      refine ⟨w, ?_⟩
      rw [hz, hw, ← mul_assoc, pow_succ]

-- every ideal of a Galois ring is a power of the ideal generated by p
theorem eq_span_pow_of_ideal {p a : ℕ} (hp : p.Prime) (ha : 1 ≤ a)
    {h : Polynomial (ZMod (p ^ a))} (hmon : h.Monic)
    (hirr : Irreducible (h.map (zmodPowRed hp ha)))
    (I : Ideal (GalR h)) :
    ∃ j ≤ a, I = Ideal.span
      {(Ideal.Quotient.mk (Ideal.span {h}) (C (p : ZMod (p ^ a)))) ^ j} := by
  set mkCp : GalR h :=
    Ideal.Quotient.mk (Ideal.span {h}) (C (p : ZMod (p ^ a))) with hmkCp
  have key : ∀ k, k ≤ a → (∃ j ≤ k, I = Ideal.span {mkCp ^ j}) ∨
      (∀ x ∈ I, x ∈ Ideal.span {mkCp ^ (k + 1)}) := by
    intro k
    induction k with
    | zero =>
      intro _
      have hI0 : ∀ x ∈ I, x ∈ Ideal.span {mkCp ^ 0} := by
        intro x _
        simp
      rcases step_span_pow hp ha hmon hirr hI0 with h | h
      · exact Or.inl ⟨0, le_refl 0, h⟩
      · exact Or.inr h
    | succ k ih =>
      intro hk
      rcases ih (by omega) with ⟨j, hj, hjeq⟩ | h
      · exact Or.inl ⟨j, by omega, hjeq⟩
      · rcases step_span_pow hp ha hmon hirr h with h | h
        · exact Or.inl ⟨k + 1, le_refl _, h⟩
        · exact Or.inr h
  rcases key a le_rfl with ⟨j, hj, hjeq⟩ | h
  · exact ⟨j, hj, hjeq⟩
  · refine ⟨a, le_refl a, ?_⟩
    have hbot1 : I = ⊥ := eq_bot_iff.mpr (by
      intro x hx
      have hx2 := h x hx
      rwa [show Ideal.span {mkCp ^ (a + 1)} = ⊥ from by
        rw [Ideal.span_singleton_eq_bot, pow_succ, hmkCp, mk_C_p_pow_eq_zero hp ha,
          zero_mul]] at hx2)
    rw [hbot1, eq_comm, Ideal.span_singleton_eq_bot, hmkCp]
    exact mk_C_p_pow_eq_zero hp ha

-- the zero ideal of a Galois ring is primary
theorem isPrimary_bot {p a : ℕ} (hp : p.Prime) (ha : 1 ≤ a)
    {h : Polynomial (ZMod (p ^ a))} (hmon : h.Monic)
    (hirr : Irreducible (h.map (zmodPowRed hp ha))) :
    (⊥ : Ideal (GalR h)).IsPrimary := by
  rw [Ideal.isPrimary_iff]
  refine ⟨?_, ?_⟩
  · intro hbot
    apply one_ne_zero_gal hp ha hmon hirr
    have h1 : (1 : GalR h) ∈ (⊥ : Ideal (GalR h)) := by
      rw [hbot]
      exact Submodule.mem_top
    exact Ideal.mem_bot.mp h1
  · intro x y hxy
    rw [Ideal.mem_bot] at hxy
    by_cases hy : y ∈ Ideal.span
        {Ideal.Quotient.mk (Ideal.span {h}) (C (p : ZMod (p ^ a)))}
    · right
      apply Ideal.mem_radical_iff.mpr
      refine ⟨a, ?_⟩
      obtain ⟨z, hz⟩ := Ideal.mem_span_singleton.mp hy
      rw [hz, mul_pow, mk_C_p_pow_eq_zero hp ha, zero_mul]
      exact Ideal.zero_mem _
    · left
      obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective y
      have hunit : IsUnit (Ideal.Quotient.mk (Ideal.span {h}) g) := by
        by_contra hnot
        exact hy (mem_span_C_p_of_not_isUnit hp ha hmon hirr hnot)
      obtain ⟨u, hu⟩ := hunit
      have hx0 : x = 0 := by
        have hxu : x * (↑u : GalR h) = 0 := by rwa [← hu] at hxy
        calc x = (x * (↑u : GalR h)) * (↑u⁻¹ : GalR h) := by
              rw [mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]
          _ = 0 * (↑u⁻¹ : GalR h) := by rw [hxu]
          _ = 0 := zero_mul _
      rw [hx0]
      exact Ideal.zero_mem _

-- powers of the ideal generated by p are primary
theorem isPrimary_span_pow {p a : ℕ} (hp : p.Prime) (ha : 1 ≤ a)
    {h : Polynomial (ZMod (p ^ a))} (hmon : h.Monic)
    (hirr : Irreducible (h.map (zmodPowRed hp ha))) {i : ℕ} (hi : 1 ≤ i) :
    (Ideal.span {(Ideal.Quotient.mk (Ideal.span {h})
      (C (p : ZMod (p ^ a)))) ^ i}).IsPrimary := by
  rw [Ideal.isPrimary_iff]
  refine ⟨?_, ?_⟩
  · intro htop
    have hunit : IsUnit ((Ideal.Quotient.mk (Ideal.span {h})
        (C (p : ZMod (p ^ a)))) ^ i) := (Ideal.span_singleton_eq_top).mp htop
    have h0 : ((Ideal.Quotient.mk (Ideal.span {h})
        (C (p : ZMod (p ^ a)))) ^ i) ^ a = 0 := by
      rw [← pow_mul, mul_comm i a, pow_mul, mk_C_p_pow_eq_zero hp ha]
      exact zero_pow (by omega : i ≠ 0)
    have hu0 : IsUnit (((Ideal.Quotient.mk (Ideal.span {h})
        (C (p : ZMod (p ^ a)))) ^ i) ^ a) := hunit.pow a
    rw [h0] at hu0
    obtain ⟨u, hu⟩ := hu0
    have h10 : (1 : GalR h) = 0 := by
      calc (1 : GalR h) = (↑u⁻¹ : GalR h) * ↑u := by simp
        _ = (↑u⁻¹ : GalR h) * 0 := by rw [hu]
        _ = 0 := mul_zero _
    exact one_ne_zero_gal hp ha hmon hirr h10
  · intro x y hxy
    by_cases hy : y ∈ Ideal.span
        {Ideal.Quotient.mk (Ideal.span {h}) (C (p : ZMod (p ^ a)))}
    · right
      apply Ideal.mem_radical_iff.mpr
      refine ⟨a, ?_⟩
      obtain ⟨z, hz⟩ := Ideal.mem_span_singleton.mp hy
      rw [hz, mul_pow, mk_C_p_pow_eq_zero hp ha, zero_mul]
      exact Ideal.zero_mem _
    · left
      obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective y
      have hunit : IsUnit (Ideal.Quotient.mk (Ideal.span {h}) g) := by
        by_contra hnot
        exact hy (mem_span_C_p_of_not_isUnit hp ha hmon hirr hnot)
      obtain ⟨u, hu⟩ := hunit
      have hx : x = (x * (↑u : GalR h)) * (↑u⁻¹ : GalR h) := by
        rw [mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]
      rw [hx]
      have hxy' : x * (↑u : GalR h) ∈ Ideal.span {(Ideal.Quotient.mk (Ideal.span {h})
          (C (p : ZMod (p ^ a)))) ^ i} := by
        rw [← hu] at hxy
        exact hxy
      exact (Ideal.span {(Ideal.Quotient.mk (Ideal.span {h})
        (C (p : ZMod (p ^ a)))) ^ i}).mul_mem_right _ hxy'

-- Part 4: factorisation of X^n-1 over Z_q, CRT decomposition, finite claim parts

-- the cyclic ring is Audit.A5816.CycR (imported above)

-- X^n-1 is nonzero over the prime field when p does not divide n
theorem xn1_ne_zero {p n : ℕ} (hp : p.Prime) (hn : ¬ p ∣ n) :
    (X ^ n - 1 : Polynomial (ZMod p)) ≠ 0 := by
  haveI : Fact p.Prime := ⟨hp⟩
  have h1 : 1 ≤ n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h
      exact absurd (dvd_zero p) hn
    · exact h
  have hmon : (X ^ n - 1 : Polynomial (ZMod p)).Monic := by
    have h := Polynomial.monic_X_pow_sub (p := (1 : Polynomial (ZMod p))) (n := n)
      (by rw [degree_one]; exact_mod_cast h1)
    simpa using h
  exact hmon.ne_zero

-- the set of monic irreducible factors of X^n-1 over the prime field
noncomputable def xn1Factors {p n : ℕ} [Fact p.Prime] : Finset (Polynomial (ZMod p)) :=
  (UniqueFactorizationMonoid.normalizedFactors (X ^ n - 1 : Polynomial (ZMod p))).toFinset

theorem mem_xn1Factors {p n : ℕ} [Fact p.Prime] (hp : p.Prime) (hn : ¬ p ∣ n)
    {f : Polynomial (ZMod p)} :
    f ∈ xn1Factors (p := p) (n := n) ↔
      f.Monic ∧ Irreducible f ∧ f ∣ X ^ n - 1 := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hn1 := xn1_ne_zero hp hn
  rw [xn1Factors, Multiset.mem_toFinset, Polynomial.mem_normalizedFactors_iff hn1]
  tauto

-- a product of monic polynomials over a finset is monic
theorem monic_finset_prod {ι : Type*} [DecidableEq ι] {R : Type*} [CommRing R]
    {s : Finset ι} {f : ι → Polynomial R} (h : ∀ i ∈ s, (f i).Monic) :
    (∏ i ∈ s, f i).Monic := by
  induction s using Finset.induction with
  | empty => simp [Polynomial.monic_one]
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self a s)).mul
      (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))

-- the natDegree of a product of monic polynomials is the sum of the degrees
theorem natDegree_finset_prod_of_monic {ι : Type*} [DecidableEq ι] {R : Type*}
    [CommRing R] {s : Finset ι} {f : ι → Polynomial R}
    (h : ∀ i ∈ s, (f i).Monic) :
    (∏ i ∈ s, f i).natDegree = ∑ i ∈ s, (f i).natDegree := by
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha,
      (h a (Finset.mem_insert_self a s)).natDegree_mul
        (monic_finset_prod (fun i hi => h i (Finset.mem_insert_of_mem hi))),
      ih (fun i hi => h i (Finset.mem_insert_of_mem hi))]

-- X^n-1 is the product of its monic irreducible factors over the prime field
theorem xn1Factors_prod {p n : ℕ} [Fact p.Prime] (hp : p.Prime) (hn : ¬ p ∣ n) :
    ∏ f ∈ xn1Factors (p := p) (n := n), f = X ^ n - 1 := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hn1 := xn1_ne_zero hp hn
  have hsep : (X ^ n - 1 : Polynomial (ZMod p)).Separable := xn1_separable hn
  have hsq : Squarefree (X ^ n - 1 : Polynomial (ZMod p)) := hsep.squarefree
  have hnodup : (UniqueFactorizationMonoid.normalizedFactors
      (X ^ n - 1 : Polynomial (ZMod p))).Nodup :=
    (UniqueFactorizationMonoid.squarefree_iff_nodup_normalizedFactors hn1).mp hsq
  have hassoc := UniqueFactorizationMonoid.prod_normalizedFactors hn1
  have hprod_eq : ∏ f ∈ xn1Factors (p := p) (n := n), f =
      (UniqueFactorizationMonoid.normalizedFactors
        (X ^ n - 1 : Polynomial (ZMod p))).prod := by
    have hval : (xn1Factors (p := p) (n := n)).val =
        UniqueFactorizationMonoid.normalizedFactors (X ^ n - 1 : Polynomial (ZMod p)) := by
      rw [xn1Factors, Multiset.toFinset_val, Multiset.Nodup.dedup hnodup]
    show ((xn1Factors (p := p) (n := n)).val.map id).prod = _
    rw [hval, Multiset.map_id]
  rw [hprod_eq]
  have hmon_prod : (UniqueFactorizationMonoid.normalizedFactors
      (X ^ n - 1 : Polynomial (ZMod p))).prod.Monic := by
    rw [← hprod_eq]
    apply monic_finset_prod
    intro f hf
    exact ((mem_xn1Factors hp hn).mp hf).1
  have hmon_xn1 : (X ^ n - 1 : Polynomial (ZMod p)).Monic := by
    have h1 : 1 ≤ n := by
      rcases Nat.eq_zero_or_pos n with h | h
      · subst h
        exact absurd (dvd_zero p) hn
      · exact h
    have h := Polynomial.monic_X_pow_sub (p := (1 : Polynomial (ZMod p))) (n := n)
      (by rw [degree_one]; exact_mod_cast h1)
    simpa using h
  exact Polynomial.eq_of_monic_of_associated hmon_prod hmon_xn1 hassoc

-- the lifted factor over Z_q, chosen by the Hensel lift of W143
noncomputable def xn1Lift {p n a : ℕ} [Fact p.Prime] (hp : p.Prime) (hn : ¬ p ∣ n) (ha : 1 ≤ a)
    (f : ↥(xn1Factors (p := p) (n := n))) : Polynomial (ZMod (p ^ a)) :=
  Classical.choose (xn1_finite_lift hp hn ha
    ((mem_xn1Factors hp hn).mp f.2).1 ((mem_xn1Factors hp hn).mp f.2).2.1
    ((mem_xn1Factors hp hn).mp f.2).2.2)

theorem xn1Lift_spec {p n a : ℕ} [Fact p.Prime] (hp : p.Prime) (hn : ¬ p ∣ n) (ha : 1 ≤ a)
    (f : ↥(xn1Factors (p := p) (n := n))) :
    (xn1Lift hp hn ha f).Monic ∧ (xn1Lift hp hn ha f) ∣ X ^ n - 1 ∧
      (xn1Lift hp hn ha f).natDegree = (f : Polynomial (ZMod p)).natDegree ∧
      (xn1Lift hp hn ha f).map (zmodPowRed hp ha) = (f : Polynomial (ZMod p)) ∧
      Irreducible (xn1Lift hp hn ha f) := by
  have h := Classical.choose_spec (xn1_finite_lift hp hn ha
    ((mem_xn1Factors hp hn).mp f.2).1 ((mem_xn1Factors hp hn).mp f.2).2.1
    ((mem_xn1Factors hp hn).mp f.2).2.2)
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩

-- distinct lifted factors are coprime over Z_q
theorem xn1Lift_coprime {p n a : ℕ} [Fact p.Prime] (hp : p.Prime) (hn : ¬ p ∣ n) (ha : 1 ≤ a)
    {i j : ↥(xn1Factors (p := p) (n := n))} (hij : i ≠ j) :
    IsCoprime (xn1Lift hp hn ha i) (xn1Lift hp hn ha j) := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hi := (mem_xn1Factors hp hn).mp i.2
  have hj := (mem_xn1Factors hp hn).mp j.2
  have hij' : (i : Polynomial (ZMod p)) ≠ (j : Polynomial (ZMod p)) := by
    intro heq
    apply hij
    exact Subtype.ext heq
  have hndvd : ¬ (i : Polynomial (ZMod p)) ∣ (j : Polynomial (ZMod p)) := by
    intro hdvd
    have hassoc := Irreducible.associated_of_dvd hi.2.1 hj.2.1 hdvd
    have heq := Polynomial.eq_of_monic_of_associated hi.1 hj.1 hassoc
    exact hij' heq
  have hcop : IsCoprime (i : Polynomial (ZMod p)) (j : Polynomial (ZMod p)) :=
    (hi.2.1.coprime_iff_not_dvd).mpr hndvd
  obtain ⟨u0, v0, huv⟩ := hcop
  obtain ⟨u, hu, -⟩ := exists_poly_lift_zmodPow hp ha u0
  obtain ⟨v, hv, -⟩ := exists_poly_lift_zmodPow hp ha v0
  have hmap : (u * xn1Lift hp hn ha i + v * xn1Lift hp hn ha j).map
      (zmodPowRed hp ha) = 1 := by
    rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, hu, hv,
      (xn1Lift_spec hp hn ha i).2.2.2.1, (xn1Lift_spec hp hn ha j).2.2.2.1]
    exact huv
  have hsub : (u * xn1Lift hp hn ha i + v * xn1Lift hp hn ha j - 1).map
      (zmodPowRed hp ha) = 0 := by
    rw [Polynomial.map_sub, hmap, Polynomial.map_one, sub_self]
  obtain ⟨e, he⟩ := exists_C_mul_of_map_eq_zero hp ha hsub
  have heq : u * xn1Lift hp hn ha i + v * xn1Lift hp hn ha j =
      1 + C (p : ZMod (p ^ a)) * e := by
    linear_combination he
  have hunit : IsUnit (1 + C (p : ZMod (p ^ a)) * e) := by
    rw [Polynomial.isUnit_iff_coeff_isUnit_isNilpotent]
    refine ⟨?_, ?_⟩
    · have h0 : (1 + C (p : ZMod (p ^ a)) * e).coeff 0 = 1 + p * e.coeff 0 := by
        simp [coeff_add, coeff_C_mul]
      rw [h0]
      have hnil : IsNilpotent ((p : ZMod (p ^ a)) * e.coeff 0) :=
        ⟨a, by rw [mul_pow, ← Nat.cast_pow, ZMod.natCast_self (p ^ a), zero_mul]⟩
      have h2 := hnil.isUnit_add_one
      rwa [add_comm] at h2
    · intro k hk
      have hk0 : (1 + C (p : ZMod (p ^ a)) * e).coeff k = p * e.coeff k := by
        rw [coeff_add, coeff_C_mul, coeff_one, if_neg hk, zero_add]
      rw [hk0]
      exact ⟨a, by rw [mul_pow, ← Nat.cast_pow, ZMod.natCast_self (p ^ a), zero_mul]⟩
  obtain ⟨w, hw⟩ := hunit
  refine ⟨↑w⁻¹ * u, ↑w⁻¹ * v, ?_⟩
  calc (↑w⁻¹ * u) * xn1Lift hp hn ha i + (↑w⁻¹ * v) * xn1Lift hp hn ha j
      = ↑w⁻¹ * (u * xn1Lift hp hn ha i + v * xn1Lift hp hn ha j) := by ring
    _ = ↑w⁻¹ * ↑w := by rw [heq, hw]
    _ = 1 := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]

-- the lifted factors multiply to X^n-1 over Z_q
theorem xn1Lift_prod {p n a : ℕ} [Fact p.Prime] (hp : p.Prime) (hn : ¬ p ∣ n) (ha : 1 ≤ a) :
    ∏ i : ↥(xn1Factors (p := p) (n := n)), xn1Lift hp hn ha i = X ^ n - 1 := by
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : Fact (1 < p ^ a) := ⟨one_lt_pow₀ hp.one_lt (by omega)⟩
  have h1 : 1 ≤ n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h
      exact absurd (dvd_zero p) hn
    · exact h
  have hdvd : (∏ i : ↥(xn1Factors (p := p) (n := n)), xn1Lift hp hn ha i) ∣
      X ^ n - 1 := by
    have key : ∀ s : Finset ↥(xn1Factors (p := p) (n := n)),
        (∏ i ∈ s, xn1Lift hp hn ha i) ∣ X ^ n - 1 := by
      intro s
      induction s using Finset.induction with
      | empty => simp
      | @insert b s hb ih =>
        rw [Finset.prod_insert hb]
        apply IsCoprime.mul_dvd _ (xn1Lift_spec hp hn ha b).2.1 ih
        apply IsCoprime.prod_right
        intro i hi
        exact xn1Lift_coprime hp hn ha (fun heq => hb (heq ▸ hi))
    exact key Finset.univ
  have hdeg : (∏ i : ↥(xn1Factors (p := p) (n := n)),
      xn1Lift hp hn ha i).natDegree =
      (X ^ n - 1 : Polynomial (ZMod (p ^ a))).natDegree := by
    have hd1 : (∏ i : ↥(xn1Factors (p := p) (n := n)),
        xn1Lift hp hn ha i).natDegree =
        ∑ i : ↥(xn1Factors (p := p) (n := n)),
          (xn1Lift hp hn ha i).natDegree :=
      natDegree_finset_prod_of_monic (fun i _ => (xn1Lift_spec hp hn ha i).1)
    have hd2 : (∑ i : ↥(xn1Factors (p := p) (n := n)),
          (xn1Lift hp hn ha i).natDegree) =
        ∑ i : ↥(xn1Factors (p := p) (n := n)),
          (i : Polynomial (ZMod p)).natDegree := by
      apply Finset.sum_congr rfl
      intro i _
      exact (xn1Lift_spec hp hn ha i).2.2.1
    have hd3 : (∑ i : ↥(xn1Factors (p := p) (n := n)),
          (i : Polynomial (ZMod p)).natDegree) =
        (∏ f ∈ xn1Factors (p := p) (n := n), f).natDegree := by
      rw [natDegree_finset_prod_of_monic
        (fun f hf => ((mem_xn1Factors hp hn).mp hf).1)]
      exact Finset.sum_attach _ _
    have e1 : (X ^ n - 1 : Polynomial (ZMod p)).natDegree = n := by
      have h := natDegree_X_pow_sub_C (1 : ZMod p) (n := n)
      simpa using h
    have e2 : (X ^ n - 1 : Polynomial (ZMod (p ^ a))).natDegree = n := by
      have h := natDegree_X_pow_sub_C (1 : ZMod (p ^ a)) (n := n)
      simpa using h
    rw [hd1, hd2, hd3, xn1Factors_prod hp hn, e1, e2]
  have hmon_prod : (∏ i : ↥(xn1Factors (p := p) (n := n)),
      xn1Lift hp hn ha i).Monic := by
    apply monic_finset_prod
    intro i _
    exact (xn1Lift_spec hp hn ha i).1
  have hmon_xn1 : (X ^ n - 1 : Polynomial (ZMod (p ^ a))).Monic := by
    have h := Polynomial.monic_X_pow_sub (p := (1 : Polynomial (ZMod (p ^ a)))) (n := n)
      (by rw [degree_one]; exact_mod_cast h1)
    simpa using h
  exact (Polynomial.eq_of_monic_of_dvd_of_natDegree_le hmon_prod hmon_xn1 hdvd
    (le_of_eq hdeg.symm)).symm

-- CRT decomposition of the cyclic ring into Galois rings
noncomputable def crtCycR {p n a : ℕ} [Fact p.Prime] (hp : p.Prime) (hn : ¬ p ∣ n) (ha : 1 ≤ a) :
    CycR p a n ≃+* (∀ i : ↥(xn1Factors (p := p) (n := n)),
      GalR (xn1Lift hp hn ha i)) :=
  crt_equiv_of_iInf (fun i => Ideal.span {xn1Lift hp hn ha i})
    (Ideal.span {X ^ n - 1}) (by
      intro i j hij
      exact isCoprime_span_singleton.mpr (xn1Lift_coprime hp hn ha hij))
    (by
      rw [iInf_span_singleton_eq_span_prod _ (by
        intro i j hij
        exact xn1Lift_coprime hp hn ha hij)]
      rw [xn1Lift_prod hp hn ha])

theorem crtCycR_mk {p n a : ℕ} [Fact p.Prime] (hp : p.Prime) (hn : ¬ p ∣ n) (ha : 1 ≤ a)
    (x : Polynomial (ZMod (p ^ a))) (i : ↥(xn1Factors (p := p) (n := n))) :
    crtCycR hp hn ha (Ideal.Quotient.mk (Ideal.span {X ^ n - 1}) x) i =
      Ideal.Quotient.mk (Ideal.span {xn1Lift hp hn ha i}) x :=
  crt_equiv_mk _ _ _ _ x i

-- a nonzero non-unit polynomial over a field has positive degree
theorem natDegree_pos_of_not_isUnit {F : Type*} [Field F] {q : Polynomial F}
    (hq0 : q ≠ 0) (hqu : ¬ IsUnit q) : 0 < q.natDegree := by
  rcases Nat.eq_zero_or_pos q.natDegree with h | h
  · exfalso
    apply hqu
    have hce : q = C (q.coeff 0) := eq_C_of_natDegree_eq_zero h
    have hc0 : q.coeff 0 ≠ 0 := by
      intro hc0
      apply hq0
      rw [hce, hc0, map_zero]
    rw [hce]
    exact isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc0)
  · exact h

-- reduction mod p preserves irreducibility for monic divisors of X^n-1
-- proof: a putative factorisation of the reduction lifts by the Hensel
-- iteration of W135 to a factorisation of the original polynomial
theorem irreducible_map_zmodPowRed {p n a : ℕ} [Fact p.Prime] (hp : p.Prime)
    (hn : ¬ p ∣ n) (ha : 1 ≤ a) {π : Polynomial (ZMod (p ^ a))}
    (hπmon : π.Monic) (hπirr : Irreducible π) (hπdvd : π ∣ X ^ n - 1) :
    Irreducible (π.map (zmodPowRed hp ha)) := by
  haveI : Fact (1 < p ^ a) := ⟨one_lt_pow₀ hp.one_lt (by omega)⟩
  have hbar_mon : (π.map (zmodPowRed hp ha)).Monic := hπmon.map _
  have hbar_ne : π.map (zmodPowRed hp ha) ≠ 0 := hbar_mon.ne_zero
  have hdegπ : 0 < π.natDegree := by
    rcases Nat.eq_zero_or_pos π.natDegree with h | h
    · exfalso
      apply hπirr.not_isUnit
      have hce : π = C (π.coeff 0) := eq_C_of_natDegree_eq_zero h
      have hc0 : π.coeff 0 = 1 := by
        rw [← h, Polynomial.coeff_natDegree]
        exact hπmon.leadingCoeff
      rw [hce, hc0, map_one]
      exact isUnit_one
    · exact h
  have hdegbar : 0 < (π.map (zmodPowRed hp ha)).natDegree := by
    rw [hπmon.natDegree_map]
    exact hdegπ
  have hbar_nu : ¬ IsUnit (π.map (zmodPowRed hp ha)) := by
    intro hu
    obtain ⟨u, hu⟩ := hu
    have hdvd : π.map (zmodPowRed hp ha) ∣ 1 :=
      ⟨↑u⁻¹, by rw [← hu, ← Units.val_mul, mul_inv_cancel, Units.val_one]⟩
    have hle := hbar_mon.natDegree_le_of_dvd one_ne_zero hdvd
    rw [natDegree_one] at hle
    omega
  by_contra hcon
  obtain ⟨f, hf_irr, hf_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hbar_nu hbar_ne
  have hf_ne : f ≠ 0 := hf_irr.ne_zero
  have hlc_ne : f.leadingCoeff ≠ 0 := by
    intro h0
    exact hf_ne (by rw [← leadingCoeff_eq_zero]; exact h0)
  set f' := C (f.leadingCoeff)⁻¹ * f with hf'_def
  have hf'_mon : f'.Monic := by
    rw [hf'_def]
    exact monic_C_mul_of_mul_leadingCoeff_eq_one (inv_mul_cancel₀ hlc_ne)
  have hu : IsUnit (C (f.leadingCoeff)⁻¹ : Polynomial (ZMod p)) :=
    isUnit_C.mpr (isUnit_iff_ne_zero.mpr (inv_ne_zero hlc_ne))
  have hassoc : Associated f' f := by
    rw [hf'_def]
    exact associated_unit_mul_left f _ hu
  have hf'_irr : Irreducible f' := hassoc.symm.irreducible hf_irr
  have hf'_ne : f' ≠ 0 := hf'_irr.ne_zero
  have hf'_dvd : f' ∣ π.map (zmodPowRed hp ha) :=
    hassoc.dvd_iff_dvd_left.mpr hf_dvd
  obtain ⟨g, hg⟩ := hf'_dvd
  have hg_mon : g.Monic := by
    have h := hbar_mon
    rw [hg] at h
    exact hf'_mon.of_mul_monic_left h
  have hg_ne : g ≠ 0 := by
    intro h0
    rw [hg, h0, mul_zero] at hbar_ne
    exact hbar_ne rfl
  have hg_nu : ¬ IsUnit g := by
    intro hu
    apply hcon
    have hassoc : Associated (π.map (zmodPowRed hp ha)) f' := by
      rw [hg]
      exact (associated_mul_unit_right f' g hu).symm
    exact hassoc.symm.irreducible hf'_irr
  have hπdvd_bar : π.map (zmodPowRed hp ha) ∣ X ^ n - 1 := by
    have h := Polynomial.map_dvd (zmodPowRed hp ha) hπdvd
    simpa using h
  have hsep_bar : (π.map (zmodPowRed hp ha)).Separable :=
    (xn1_separable hn).of_dvd hπdvd_bar
  have hcop_fg : IsCoprime f' g := by
    have h := hsep_bar
    rw [hg] at h
    exact h.isCoprime
  have hm : 1 < p ^ a := one_lt_pow₀ hp.one_lt (by omega)
  obtain ⟨P, hPmap, hPmon, hPdeg⟩ := exists_monic_int_lift_zmod hm hπmon
  obtain ⟨F', hF'map, hF'mon, hF'deg⟩ :=
    exists_monic_int_lift_zmod (m := p) hp.one_lt hf'_mon
  obtain ⟨G', hG'map, hG'mon, hG'deg⟩ :=
    exists_monic_int_lift_zmod (m := p) hp.one_lt hg_mon
  have hdegbar2 : (π.map (zmodPowRed hp ha)).natDegree =
      f'.natDegree + g.natDegree := by
    rw [hg, natDegree_mul hf'_ne hg_ne]
  have hdeg : P.natDegree = F'.natDegree + G'.natDegree := by
    rw [hPdeg, hF'deg, hG'deg, ← hdegbar2, hπmon.natDegree_map]
  have hcop : IsCoprime (F'.map (Int.castRingHom (ZMod p)))
      (G'.map (Int.castRingHom (ZMod p))) := by
    rw [hF'map, hG'map]
    exact hcop_fg
  have hcomp : Int.castRingHom (ZMod p) =
      (zmodPowRed hp ha).comp (Int.castRingHom (ZMod (p ^ a))) := by
    apply RingHom.ext
    intro n
    simp [zmodPowRed]
  have hPmodp : P.map (Int.castRingHom (ZMod p)) =
      π.map (zmodPowRed hp ha) := by
    rw [hcomp, ← Polynomial.map_map, hPmap]
  have hfh : ∃ e : Polynomial ℤ, P - F' * G' = C (p : ℤ) * e := by
    apply exists_C_mul_of_map_eq
    rw [Polynomial.map_mul, hF'map, hG'map, ← hg, hPmodp]
  obtain ⟨Ga, Ha, hGa_mon, hHa_mon, hGa_deg, hHa_deg, hGaH, -, -, -⟩ :=
    coprime_lift hp hPmon hF'mon hG'mon hdeg hcop hfh a ha
  obtain ⟨e, he⟩ := hGaH
  have hcast : (Int.castRingHom (ZMod (p ^ a))) ((p : ℤ) ^ a) = 0 := by
    show (((p : ℤ) ^ a : ℤ) : ZMod (p ^ a)) = 0
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd, Nat.cast_pow]
  have hRHS : (C ((p : ℤ) ^ a) * e).map (Int.castRingHom (ZMod (p ^ a))) = 0 := by
    rw [Polynomial.map_mul, Polynomial.map_C, hcast, map_zero, zero_mul]
  have hφ : (P - Ga * Ha).map (Int.castRingHom (ZMod (p ^ a))) =
      (C ((p : ℤ) ^ a) * e).map (Int.castRingHom (ZMod (p ^ a))) := by rw [he]
  rw [hRHS] at hφ
  rw [Polynomial.map_sub, Polynomial.map_mul, hPmap] at hφ
  have hπeq : π = (Ga.map (Int.castRingHom (ZMod (p ^ a)))) *
      (Ha.map (Int.castRingHom (ZMod (p ^ a)))) := sub_eq_zero.mp hφ
  have hGa_nu : ¬ IsUnit (Ga.map (Int.castRingHom (ZMod (p ^ a)))) := by
    intro hu
    obtain ⟨u, hu⟩ := hu
    have hdvd : Ga.map (Int.castRingHom (ZMod (p ^ a))) ∣ 1 :=
      ⟨↑u⁻¹, by rw [← hu, ← Units.val_mul, mul_inv_cancel, Units.val_one]⟩
    have hle := (hGa_mon.map _).natDegree_le_of_dvd one_ne_zero hdvd
    rw [natDegree_one] at hle
    have hpos : 0 < (Ga.map (Int.castRingHom (ZMod (p ^ a)))).natDegree := by
      rw [hGa_mon.natDegree_map, hGa_deg, hF'deg]
      exact natDegree_pos_of_not_isUnit hf'_ne hf'_irr.not_isUnit
    omega
  have hHa_nu : ¬ IsUnit (Ha.map (Int.castRingHom (ZMod (p ^ a)))) := by
    intro hu
    obtain ⟨u, hu⟩ := hu
    have hdvd : Ha.map (Int.castRingHom (ZMod (p ^ a))) ∣ 1 :=
      ⟨↑u⁻¹, by rw [← hu, ← Units.val_mul, mul_inv_cancel, Units.val_one]⟩
    have hle := (hHa_mon.map _).natDegree_le_of_dvd one_ne_zero hdvd
    rw [natDegree_one] at hle
    have hpos : 0 < (Ha.map (Int.castRingHom (ZMod (p ^ a)))).natDegree := by
      rw [hHa_mon.natDegree_map, hHa_deg, hG'deg]
      exact natDegree_pos_of_not_isUnit hg_ne hg_nu
    omega
  have hsplit := hπirr.isUnit_or_isUnit hπeq
  rcases hsplit with h | h
  · exact hGa_nu h
  · exact hHa_nu h

-- the uniqueness part of the Hensel lift, stated separately
theorem xn1Lift_unique {p n a : ℕ} [Fact p.Prime] (hp : p.Prime) (hn : ¬ p ∣ n)
    (ha : 1 ≤ a) (f : ↥(xn1Factors (p := p) (n := n)))
    {h' : Polynomial (ZMod (p ^ a))} (h'mon : h'.Monic)
    (h'deg : h'.natDegree = (f : Polynomial (ZMod p)).natDegree)
    (h'dvd : h' ∣ X ^ n - 1)
    (h'map : h'.map (zmodPowRed hp ha) = (f : Polynomial (ZMod p))) :
    h' = xn1Lift hp hn ha f := by
  have h := Classical.choose_spec (xn1_finite_lift hp hn ha
    ((mem_xn1Factors hp hn).mp f.2).1 ((mem_xn1Factors hp hn).mp f.2).2.1
    ((mem_xn1Factors hp hn).mp f.2).2.2)
  exact h.2.2.2.2.2 h' h'mon h'deg h'dvd h'map

-- every monic irreducible divisor of X^n-1 over Z_q is one of the lifts
theorem eq_xn1Lift_of_monic_irreducible_dvd {p n a : ℕ} [Fact p.Prime] (hp : p.Prime)
    (hn : ¬ p ∣ n) (ha : 1 ≤ a) {π : Polynomial (ZMod (p ^ a))}
    (hπmon : π.Monic) (hπirr : Irreducible π) (hπdvd : π ∣ X ^ n - 1) :
    ∃ i : ↥(xn1Factors (p := p) (n := n)), π = xn1Lift hp hn ha i := by
  have hbar_irr := irreducible_map_zmodPowRed hp hn ha hπmon hπirr hπdvd
  have hmem : π.map (zmodPowRed hp ha) ∈ xn1Factors (p := p) (n := n) := by
    rw [mem_xn1Factors hp hn]
    refine ⟨hπmon.map _, hbar_irr, ?_⟩
    have h := Polynomial.map_dvd (zmodPowRed hp ha) hπdvd
    simpa using h
  refine ⟨⟨π.map (zmodPowRed hp ha), hmem⟩, ?_⟩
  apply xn1Lift_unique hp hn ha _ hπmon _ hπdvd rfl
  rw [hπmon.natDegree_map]

-- Part 5: helpers for the claim proofs, and the finite parts of claim_1/2/3

-- the span of {0, y} is the span of {y}
theorem span_zero_pair {R : Type*} [CommRing R] (y : R) :
    Ideal.span ({0, y} : Set R) = Ideal.span {y} := by
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro z (rfl | rfl)
    · exact Ideal.zero_mem _
    · exact Ideal.subset_span (Set.mem_singleton _)
  · rw [Ideal.span_le]
    intro z hz
    exact Ideal.subset_span (Set.mem_insert_of_mem _ hz)

-- spans of singletons and pairs commute with taking products of ideals
theorem span_singleton_pi {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : ι → Type*} [∀ i, CommRing (S i)] (x : ∀ i, S i) :
    Ideal.span {x} = Ideal.pi (fun i => Ideal.span {x i}) := by
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro y (rfl : y = x)
    exact (Ideal.mem_pi _ _).mpr fun i => Ideal.mem_span_singleton_self _
  · intro y hy
    rw [Ideal.mem_pi] at hy
    choose c hc using (fun i => Ideal.mem_span_singleton.mp (hy i))
    exact Ideal.mem_span_singleton.mpr ⟨c, funext fun i => hc i⟩

theorem span_pair_pi {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : ι → Type*} [∀ i, CommRing (S i)] (x y : ∀ i, S i) :
    Ideal.span {x, y} = Ideal.pi (fun i => Ideal.span {x i, y i}) := by
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro z (rfl | rfl)
    · exact (Ideal.mem_pi _ _).mpr fun i =>
        Ideal.subset_span (Set.mem_insert _ _)
    · exact (Ideal.mem_pi _ _).mpr fun i =>
        Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  · intro z hz
    rw [Ideal.mem_pi] at hz
    choose c d hcd using (fun i => Ideal.mem_span_pair.mp (hz i))
    refine Ideal.mem_span_pair.mpr ⟨c, d, ?_⟩
    funext i
    exact hcd i

-- primality and primariness are preserved by comap and map along an equiv
theorem isPrime_comap_equiv {R S : Type*} [CommRing R] [CommRing S]
    (e : R ≃+* S) {I : Ideal S} :
    (I.comap (e : R →+* S)).IsPrime ↔ I.IsPrime := by
  have hcoe : ∀ z : R, (e : R →+* S) z = e z := fun _ => rfl
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · intro htop
      apply h.ne_top
      rw [htop]
      exact Ideal.comap_top
    · intro x y hxy
      have h1 : (e.symm x) * (e.symm y) ∈ I.comap (e : R →+* S) := by
        rw [Ideal.mem_comap, hcoe, map_mul, e.apply_symm_apply, e.apply_symm_apply]
        exact hxy
      rcases h.mem_or_mem h1 with h2 | h2
      · left
        rw [Ideal.mem_comap, hcoe, e.apply_symm_apply] at h2
        exact h2
      · right
        rw [Ideal.mem_comap, hcoe, e.apply_symm_apply] at h2
        exact h2
  · intro h
    refine ⟨?_, ?_⟩
    · intro htop
      apply h.ne_top
      have h1 : (1 : R) ∈ I.comap (e : R →+* S) := by
        rw [htop]
        exact Submodule.mem_top
      rw [Ideal.mem_comap, hcoe, map_one] at h1
      rw [Ideal.eq_top_iff_one]
      exact h1
    · intro x y hxy
      rw [Ideal.mem_comap, hcoe, map_mul] at hxy
      rcases h.mem_or_mem hxy with h2 | h2
      · left
        rw [Ideal.mem_comap, hcoe]
        exact h2
      · right
        rw [Ideal.mem_comap, hcoe]
        exact h2

theorem isPrimary_comap_equiv {R S : Type*} [CommRing R] [CommRing S]
    (e : R ≃+* S) {I : Ideal S} :
    (I.comap (e : R →+* S)).IsPrimary ↔ I.IsPrimary := by
  have hcoe : ∀ z : R, (e : R →+* S) z = e z := fun _ => rfl
  constructor
  · intro h
    rw [Ideal.isPrimary_iff] at h ⊢
    refine ⟨?_, ?_⟩
    · intro htop
      apply h.1
      rw [htop]
      exact Ideal.comap_top
    · intro x y hxy
      have h1 : (e.symm x) * (e.symm y) ∈ I.comap (e : R →+* S) := by
        rw [Ideal.mem_comap, hcoe, map_mul, e.apply_symm_apply, e.apply_symm_apply]
        exact hxy
      rcases h.2 h1 with h2 | h2
      · left
        rw [Ideal.mem_comap, hcoe, e.apply_symm_apply] at h2
        exact h2
      · right
        rw [Ideal.mem_radical_iff] at h2 ⊢
        obtain ⟨n, hn⟩ := h2
        refine ⟨n, ?_⟩
        rw [Ideal.mem_comap, hcoe, map_pow, e.apply_symm_apply] at hn
        exact hn
  · intro h
    rw [Ideal.isPrimary_iff] at h ⊢
    refine ⟨?_, ?_⟩
    · intro htop
      apply h.1
      have h1 : (1 : R) ∈ I.comap (e : R →+* S) := by
        rw [htop]
        exact Submodule.mem_top
      rw [Ideal.mem_comap, hcoe, map_one] at h1
      rw [Ideal.eq_top_iff_one]
      exact h1
    · intro x y hxy
      rw [Ideal.mem_comap, hcoe, map_mul] at hxy
      rcases h.2 hxy with h2 | h2
      · left
        rw [Ideal.mem_comap, hcoe]
        exact h2
      · right
        rw [Ideal.mem_radical_iff] at h2 ⊢
        obtain ⟨n, hn⟩ := h2
        refine ⟨n, ?_⟩
        rw [Ideal.mem_comap, hcoe, map_pow]
        exact hn

theorem isPrime_map_equiv {R S : Type*} [CommRing R] [CommRing S]
    (e : R ≃+* S) {I : Ideal R} :
    (I.map (e : R →+* S)).IsPrime ↔ I.IsPrime := by
  have hcoe : ∀ z : R, (e : R →+* S) z = e z := fun _ => rfl
  have hcoe2 : ∀ z : S, (e.symm : S →+* R) z = e.symm z := fun _ => rfl
  have hsurj : Function.Surjective (e : R →+* S) := e.surjective
  have hmap : I.map (e : R →+* S) = I.comap (e.symm : S →+* R) := by
    ext x
    rw [Ideal.mem_map_iff_of_surjective _ hsurj, Ideal.mem_comap]
    constructor
    · rintro ⟨y, hy, rfl⟩
      rw [hcoe, hcoe2, e.symm_apply_apply]
      exact hy
    · intro hx
      exact ⟨e.symm x, hx, e.apply_symm_apply x⟩
  rw [hmap]
  exact isPrime_comap_equiv e.symm

theorem isPrimary_map_equiv {R S : Type*} [CommRing R] [CommRing S]
    (e : R ≃+* S) {I : Ideal R} :
    (I.map (e : R →+* S)).IsPrimary ↔ I.IsPrimary := by
  have hcoe : ∀ z : R, (e : R →+* S) z = e z := fun _ => rfl
  have hcoe2 : ∀ z : S, (e.symm : S →+* R) z = e.symm z := fun _ => rfl
  have hsurj : Function.Surjective (e : R →+* S) := e.surjective
  have hmap : I.map (e : R →+* S) = I.comap (e.symm : S →+* R) := by
    ext x
    rw [Ideal.mem_map_iff_of_surjective _ hsurj, Ideal.mem_comap]
    constructor
    · rintro ⟨y, hy, rfl⟩
      rw [hcoe, hcoe2, e.symm_apply_apply]
      exact hy
    · intro hx
      exact ⟨e.symm x, hx, e.apply_symm_apply x⟩
  rw [hmap]
  exact isPrimary_comap_equiv e.symm

theorem comap_map_equiv {R S : Type*} [CommRing R] [CommRing S]
    (e : R ≃+* S) (I : Ideal R) :
    (I.map (e : R →+* S)).comap (e : R →+* S) = I := by
  have hsurj : Function.Surjective (e : R →+* S) := e.surjective
  ext x
  rw [Ideal.mem_comap, Ideal.mem_map_iff_of_surjective _ hsurj]
  constructor
  · rintro ⟨y, hy, hyx⟩
    have h : y = x := e.injective hyx
    rwa [h] at hy
  · intro hx
    exact ⟨x, hx, rfl⟩

-- the class of a lifted factor is a unit in the other Galois components
theorem isUnit_mk_of_coprime {p n a : ℕ} [Fact p.Prime] (hp : p.Prime) (hn : ¬ p ∣ n)
    (ha : 1 ≤ a) {i j : ↥(xn1Factors (p := p) (n := n))} (hij : i ≠ j) :
    IsUnit (Ideal.Quotient.mk (Ideal.span {xn1Lift hp hn ha j})
      (xn1Lift hp hn ha i)) := by
  obtain ⟨u, v, huv⟩ := xn1Lift_coprime hp hn ha hij
  have h0 : Ideal.Quotient.mk (Ideal.span {xn1Lift hp hn ha j})
      (xn1Lift hp hn ha j) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  have h2 : Ideal.Quotient.mk (Ideal.span {xn1Lift hp hn ha j}) u *
      Ideal.Quotient.mk (Ideal.span {xn1Lift hp hn ha j})
        (xn1Lift hp hn ha i) = 1 := by
    have h1 := congrArg
      (Ideal.Quotient.mk (Ideal.span {xn1Lift hp hn ha j})) huv
    rw [map_add, map_mul, map_mul, h0, mul_zero, add_zero, map_one] at h1
    exact h1
  exact ⟨⟨Ideal.Quotient.mk _ (xn1Lift hp hn ha i),
    Ideal.Quotient.mk _ u, by rw [mul_comm]; exact h2, h2⟩, rfl⟩

-- the CRT map as a ring hom, so its codomain is fixed
noncomputable abbrev crtCycRHom {p n a : ℕ} [Fact p.Prime] (hp : p.Prime) (hn : ¬ p ∣ n)
    (ha : 1 ≤ a) :
    CycR p a n →+* (∀ i : ↥(xn1Factors (p := p) (n := n)),
      GalR (xn1Lift hp hn ha i)) :=
  crtCycR hp hn ha

-- the CRT map on classes, with the map written as a ring hom
theorem crtCycR_mk' {p n a : ℕ} [Fact p.Prime] (hp : p.Prime) (hn : ¬ p ∣ n)
    (ha : 1 ≤ a) (x : Polynomial (ZMod (p ^ a)))
    (i : ↥(xn1Factors (p := p) (n := n))) :
    ((crtCycRHom hp hn ha)
      (Ideal.Quotient.mk (Ideal.span {X ^ n - 1}) x)) i =
      Ideal.Quotient.mk (Ideal.span {xn1Lift hp hn ha i}) x :=
  crtCycR_mk hp hn ha x i

-- the image of a principal ideal generated by a lifted factor
theorem map_span_mk_lift {p n a : ℕ} [Fact p.Prime] (hp : p.Prime) (hn : ¬ p ∣ n)
    (ha : 1 ≤ a) (i₀ : ↥(xn1Factors (p := p) (n := n))) :
    (Ideal.span {Ideal.Quotient.mk (Ideal.span {X ^ n - 1}) (xn1Lift hp hn ha i₀)}).map (crtCycRHom hp hn ha) =
      Ideal.pi (fun i => if i = i₀ then ⊥ else ⊤) := by
  rw [Ideal.map_span, Set.image_singleton, span_singleton_pi]
  have hfun : (fun i => Ideal.span {(crtCycRHom hp hn ha
        (Ideal.Quotient.mk (Ideal.span {X ^ n - 1}) (xn1Lift hp hn ha i₀))) i}) =
      (fun i => if i = i₀ then (⊥ : Ideal (GalR (xn1Lift hp hn ha i))) else ⊤) := by
    funext i
    by_cases hi : i = i₀
    · subst hi
      rw [if_pos rfl, crtCycR_mk', Ideal.span_singleton_eq_bot]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
    · rw [if_neg hi, crtCycR_mk', Ideal.span_singleton_eq_top]
      exact isUnit_mk_of_coprime hp hn ha (Ne.symm hi)
  rw [hfun]

-- the image of a two-generator ideal
theorem map_span_pair_mk_lift {p n a : ℕ} [Fact p.Prime] (hp : p.Prime) (hn : ¬ p ∣ n)
    (ha : 1 ≤ a) (i₀ : ↥(xn1Factors (p := p) (n := n))) (j : ℕ) :
    (Ideal.span {Ideal.Quotient.mk (Ideal.span {X ^ n - 1}) (xn1Lift hp hn ha i₀), Ideal.Quotient.mk (Ideal.span {X ^ n - 1}) (C ((p : ZMod (p ^ a)) ^ j))}).map (crtCycRHom hp hn ha) =
      Ideal.pi (fun i => if i = i₀ then Ideal.span {(Ideal.Quotient.mk (Ideal.span {xn1Lift hp hn ha i}) (C (p : ZMod (p ^ a)))) ^ j} else ⊤) := by
  rw [Ideal.map_span, Set.image_pair, span_pair_pi]
  have hfun : (fun i => Ideal.span {(crtCycRHom hp hn ha
        (Ideal.Quotient.mk (Ideal.span {X ^ n - 1}) (xn1Lift hp hn ha i₀))) i,
      (crtCycRHom hp hn ha
        (Ideal.Quotient.mk (Ideal.span {X ^ n - 1})
          (C ((p : ZMod (p ^ a)) ^ j)))) i}) =
      (fun i => if i = i₀ then
        Ideal.span {(Ideal.Quotient.mk (Ideal.span {xn1Lift hp hn ha i})
          (C (p : ZMod (p ^ a)))) ^ j} else ⊤) := by
    funext i
    by_cases hi : i = i₀
    · rw [hi]
      rw [if_pos rfl, crtCycR_mk', crtCycR_mk']
      have h0 : Ideal.Quotient.mk (Ideal.span {xn1Lift hp hn ha i₀})
          (xn1Lift hp hn ha i₀) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
      have hpow : Ideal.Quotient.mk (Ideal.span {xn1Lift hp hn ha i₀})
          (C ((p : ZMod (p ^ a)) ^ j)) =
          (Ideal.Quotient.mk (Ideal.span {xn1Lift hp hn ha i₀})
            (C (p : ZMod (p ^ a)))) ^ j := by
        rw [← map_pow]
        congr 1
        rw [map_pow]
      rw [h0, hpow, span_zero_pair]
    · rw [if_neg hi, crtCycR_mk', crtCycR_mk', Ideal.eq_top_iff_one]
      obtain ⟨u, hu⟩ := isUnit_mk_of_coprime hp hn ha (Ne.symm hi)
      have h1 : (1 : GalR (xn1Lift hp hn ha i)) =
          Ideal.Quotient.mk (Ideal.span {xn1Lift hp hn ha i})
            (xn1Lift hp hn ha i₀) * ↑u⁻¹ := by
        rw [← hu, ← Units.val_mul, mul_inv_cancel, Units.val_one]
      rw [h1]
      exact Ideal.mul_mem_right _ _
        (Ideal.subset_span (Set.mem_insert _ _))
  rw [hfun]

-- membership in the maximal ideal of a Galois ring, in terms of the reduction
theorem mem_span_mk_C_p_iff {p a : ℕ} (hp : p.Prime) (ha : 1 ≤ a)
    {h : Polynomial (ZMod (p ^ a))} (hmon : h.Monic)
    (hirr : Irreducible (h.map (zmodPowRed hp ha)))
    (f : Polynomial (ZMod (p ^ a))) :
    Ideal.Quotient.mk (Ideal.span {h}) f ∈ Ideal.span {Ideal.Quotient.mk (Ideal.span {h}) (C (p : ZMod (p ^ a)))} ↔
      h.map (zmodPowRed hp ha) ∣ f.map (zmodPowRed hp ha) := by
  constructor
  · intro hf
    rw [Ideal.mem_span_singleton] at hf
    obtain ⟨c, hc⟩ := hf
    obtain ⟨d, rfl⟩ := Ideal.Quotient.mk_surjective c
    rw [← map_mul] at hc
    have hmem : f - C (p : ZMod (p ^ a)) * d ∈ Ideal.span {h} := by
      rw [← Ideal.Quotient.eq]
      exact hc
    rw [Ideal.mem_span_singleton] at hmem
    obtain ⟨e, he⟩ := hmem
    have hfeq : f = C (p : ZMod (p ^ a)) * d + h * e := by
      linear_combination he
    have hCp : (C (p : ZMod (p ^ a))).map (zmodPowRed hp ha) = 0 := by
      rw [Polynomial.map_C]
      have h0 : (zmodPowRed hp ha) (p : ZMod (p ^ a)) = 0 := by simp [zmodPowRed]
      rw [h0, map_zero]
    refine ⟨e.map (zmodPowRed hp ha), ?_⟩
    rw [hfeq, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, hCp,
      zero_mul, zero_add]
  · intro hdvd
    obtain ⟨q, hq⟩ := hdvd
    obtain ⟨d, hd, -⟩ := exists_poly_lift_zmodPow hp ha q
    have hsub : (f - h * d).map (zmodPowRed hp ha) = 0 := by
      rw [Polynomial.map_sub, Polynomial.map_mul, hd, ← hq, sub_self]
    obtain ⟨e, he⟩ := exists_C_mul_of_map_eq_zero hp ha hsub
    have hfeq : f = h * d + C (p : ZMod (p ^ a)) * e := by
      linear_combination he
    have hh0 : Ideal.Quotient.mk (Ideal.span {h}) h = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
    rw [Ideal.mem_span_singleton]
    refine ⟨Ideal.Quotient.mk (Ideal.span {h}) e, ?_⟩
    rw [hfeq, map_add, map_mul, map_mul, hh0, zero_mul, zero_add]

-- the maximal ideal of a Galois ring is prime
theorem isPrime_span_mk_C_p {p a : ℕ} (hp : p.Prime) (ha : 1 ≤ a)
    {h : Polynomial (ZMod (p ^ a))} (hmon : h.Monic)
    (hirr : Irreducible (h.map (zmodPowRed hp ha))) :
    (Ideal.span {Ideal.Quotient.mk (Ideal.span {h}) (C (p : ZMod (p ^ a)))} : Ideal (GalR h)).IsPrime := by
  haveI : Fact p.Prime := ⟨hp⟩
  refine ⟨?_, ?_⟩
  · intro htop
    have hunit : IsUnit (Ideal.Quotient.mk (Ideal.span {h})
        (C (p : ZMod (p ^ a)))) := by
      rw [← Ideal.span_singleton_eq_top]
      exact htop
    have h0 := mk_C_p_pow_eq_zero hp ha (h := h)
    have hunit0 : IsUnit ((Ideal.Quotient.mk (Ideal.span {h})
        (C (p : ZMod (p ^ a)))) ^ a) := hunit.pow a
    rw [h0] at hunit0
    obtain ⟨u, hu⟩ := hunit0
    have h10 : (1 : GalR h) = 0 := by
      calc (1 : GalR h) = ↑u * ↑u⁻¹ := by
            rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
        _ = 0 * ↑u⁻¹ := by rw [hu]
        _ = 0 := zero_mul _
    exact one_ne_zero_gal hp ha hmon hirr h10
  · intro x y hxy
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [← map_mul] at hxy
    rw [mem_span_mk_C_p_iff hp ha hmon hirr] at hxy
    rw [Polynomial.map_mul] at hxy
    have hprime : Prime (h.map (zmodPowRed hp ha)) := hirr.prime
    rcases hprime.dvd_or_dvd hxy with hd | hd
    · left
      rw [mem_span_mk_C_p_iff hp ha hmon hirr]
      exact hd
    · right
      rw [mem_span_mk_C_p_iff hp ha hmon hirr]
      exact hd

-- Part 6: the finite parts of claim_1, claim_2, claim_3

-- claim_1, finite part: prime ideals of Z_q[X]/(X^n-1)
theorem claim_1_finite : ∀ (p n a : ℕ), p.Prime → 0 < n → 0 < a → ¬ p ∣ n →
    ∀ I : Ideal (CycR p a n),
      (I = ⊥ ∨ I = ⊤ ∨ I.IsPrime) ↔
        I = ⊥ ∨ I = ⊤ ∨
          ∃ π : Polynomial (ZMod (p ^ a)),
            π.Monic ∧ Irreducible π ∧ π ∣ X ^ n - 1 ∧
              I = Ideal.span {Ideal.Quotient.mk _ π, Ideal.Quotient.mk _ (C (p : ZMod (p ^ a)))} := by
  intro p n a hp hn0 ha hn I
  haveI : Fact p.Prime := ⟨hp⟩
  have ha1 : 1 ≤ a := ha
  constructor
  · rintro (rfl | rfl | hI)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · right; right
      have hmap : (I.map (crtCycRHom hp hn ha1)).IsPrime :=
        (isPrime_map_equiv (crtCycR hp hn ha1)).mpr hI
      rw [pi_ideal_eq (P := I.map (crtCycRHom hp hn ha1))] at hmap
      rw [isPrime_pi_iff] at hmap
      obtain ⟨i₀, hi₀prime, hi₀top⟩ := hmap
      have hirr_red : Irreducible ((xn1Lift hp hn ha1 i₀).map (zmodPowRed hp ha1)) := by
        rw [(xn1Lift_spec hp hn ha1 i₀).2.2.2.1]
        exact ((mem_xn1Factors hp hn).mp i₀.2).2.1
      have hcomp : (I.map (crtCycRHom hp hn ha1)).map
          (Pi.evalRingHom (fun i => GalR (xn1Lift hp hn ha1 i)) i₀) =
          Ideal.span {Ideal.Quotient.mk (Ideal.span {xn1Lift hp hn ha1 i₀}) (C (p : ZMod (p ^ a)))} :=
        eq_span_mk_C_p_of_isPrime hp ha1 (xn1Lift_spec hp hn ha1 i₀).1 hirr_red hi₀prime
      refine ⟨xn1Lift hp hn ha1 i₀, (xn1Lift_spec hp hn ha1 i₀).1,
        (xn1Lift_spec hp hn ha1 i₀).2.2.2.2, (xn1Lift_spec hp hn ha1 i₀).2.1, ?_⟩
      rw [show (C (p : ZMod (p ^ a))) = C ((p : ZMod (p ^ a)) ^ 1) by rw [pow_one]]
      have hKJ : (fun i => if i = i₀ then
            Ideal.span {(Ideal.Quotient.mk (Ideal.span {xn1Lift hp hn ha1 i})
              (C (p : ZMod (p ^ a)))) ^ 1} else ⊤) =
            (fun i => (I.map (crtCycRHom hp hn ha1)).map (Pi.evalRingHom _ i)) := by
        funext i
        by_cases hi : i = i₀
        · subst hi
          rw [if_pos rfl, pow_one]
          exact hcomp.symm
        · rw [if_neg hi]
          exact (hi₀top i hi).symm
      have hmapS : (Ideal.span {Ideal.Quotient.mk (Ideal.span {X ^ n - 1}) (xn1Lift hp hn ha1 i₀), Ideal.Quotient.mk (Ideal.span {X ^ n - 1}) (C ((p : ZMod (p ^ a)) ^ 1))}).map (crtCycRHom hp hn ha1) = I.map (crtCycRHom hp hn ha1) := by
        rw [map_span_pair_mk_lift hp hn ha1 i₀ 1,
          pi_ideal_eq (P := I.map (crtCycRHom hp hn ha1)), hKJ]
      have h1 := congrArg (Ideal.comap (crtCycRHom hp hn ha1)) hmapS
      rw [comap_map_equiv, comap_map_equiv] at h1
      exact h1.symm
  · rintro (rfl | rfl | ⟨π, hπmon, hπirr, hπdvd, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · right; right
      obtain ⟨i₀, hπeq⟩ := eq_xn1Lift_of_monic_irreducible_dvd hp hn ha1 hπmon hπirr hπdvd
      have hirr_red : Irreducible ((xn1Lift hp hn ha1 i₀).map (zmodPowRed hp ha1)) := by
        rw [(xn1Lift_spec hp hn ha1 i₀).2.2.2.1]
        exact ((mem_xn1Factors hp hn).mp i₀.2).2.1
      have hmap : (Ideal.span {Ideal.Quotient.mk (Ideal.span {X ^ n - 1}) π, Ideal.Quotient.mk (Ideal.span {X ^ n - 1}) (C (p : ZMod (p ^ a)))}).map (crtCycRHom hp hn ha1) =
          Ideal.pi (fun i => if i = i₀ then Ideal.span {(Ideal.Quotient.mk (Ideal.span {xn1Lift hp hn ha1 i}) (C (p : ZMod (p ^ a)))) ^ 1} else ⊤) := by
        rw [hπeq]
        conv_lhs => rw [show (C (p : ZMod (p ^ a))) = C ((p : ZMod (p ^ a)) ^ 1) by
          rw [pow_one]]
        rw [map_span_pair_mk_lift hp hn ha1 i₀ 1]
      have hprim : (Ideal.pi (fun i => if i = i₀ then Ideal.span {(Ideal.Quotient.mk (Ideal.span {xn1Lift hp hn ha1 i}) (C (p : ZMod (p ^ a)))) ^ 1} else ⊤)).IsPrime := by
        rw [isPrime_pi_iff]
        refine ⟨i₀, ?_, ?_⟩
        · rw [if_pos rfl, pow_one]
          exact isPrime_span_mk_C_p hp ha1 (xn1Lift_spec hp hn ha1 i₀).1 hirr_red
        · intro j hj
          rw [if_neg hj]
      have hmapprim : ((Ideal.span {Ideal.Quotient.mk (Ideal.span {X ^ n - 1}) π, Ideal.Quotient.mk (Ideal.span {X ^ n - 1}) (C (p : ZMod (p ^ a)))}).map (crtCycRHom hp hn ha1)).IsPrime := by
        rw [hmap]
        exact hprim
      exact (isPrime_map_equiv (crtCycR hp hn ha1)).mp hmapprim

-- claim_2, finite part: primary ideals of Z_q[X]/(X^n-1)
theorem claim_2_finite : ∀ (p n a : ℕ), p.Prime → 0 < n → 0 < a → ¬ p ∣ n →
    ∀ I : Ideal (CycR p a n),
      (I = ⊥ ∨ I = ⊤ ∨ I.IsPrimary) ↔
        I = ⊥ ∨ I = ⊤ ∨
          (∃ π : Polynomial (ZMod (p ^ a)),
            π.Monic ∧ Irreducible π ∧ π ∣ X ^ n - 1 ∧
              I = Ideal.span {Ideal.Quotient.mk _ π}) ∨
          ∃ (π : Polynomial (ZMod (p ^ a))) (i : ℕ),
            π.Monic ∧ Irreducible π ∧ π ∣ X ^ n - 1 ∧ 1 ≤ i ∧ i < a ∧
              I = Ideal.span {Ideal.Quotient.mk _ π, Ideal.Quotient.mk _ (C ((p : ZMod (p ^ a)) ^ i))} := by
  intro p n a hp hn0 ha hn I
  haveI : Fact p.Prime := ⟨hp⟩
  have ha1 : 1 ≤ a := ha
  constructor
  · rintro (rfl | rfl | hI)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · right; right
      have hmap : (I.map (crtCycRHom hp hn ha1)).IsPrimary :=
        (isPrimary_map_equiv (crtCycR hp hn ha1)).mpr hI
      rw [pi_ideal_eq (P := I.map (crtCycRHom hp hn ha1))] at hmap
      rw [isPrimary_pi_iff] at hmap
      obtain ⟨i₀, hi₀prim, hi₀top⟩ := hmap
      have hirr_red : Irreducible ((xn1Lift hp hn ha1 i₀).map (zmodPowRed hp ha1)) := by
        rw [(xn1Lift_spec hp hn ha1 i₀).2.2.2.1]
        exact ((mem_xn1Factors hp hn).mp i₀.2).2.1
      have hmon : (xn1Lift hp hn ha1 i₀).Monic := (xn1Lift_spec hp hn ha1 i₀).1
      obtain ⟨j, hj, hcomp⟩ :=
        eq_span_pow_of_ideal hp ha1 hmon hirr_red
          ((I.map (crtCycRHom hp hn ha1)).map
            (Pi.evalRingHom (fun i => GalR (xn1Lift hp hn ha1 i)) i₀))
      rcases Nat.eq_zero_or_pos j with hj0 | hjpos
      · exfalso
        have htop : (I.map (crtCycRHom hp hn ha1)).map
            (Pi.evalRingHom (fun i => GalR (xn1Lift hp hn ha1 i)) i₀) = ⊤ := by
          rw [hcomp, hj0, pow_zero]
          exact Ideal.span_singleton_eq_top.mpr isUnit_one
        exact (Ideal.isPrimary_iff.mp hi₀prim).1 htop
      · rcases lt_or_ge j a with hja | hja
        · right
          refine ⟨xn1Lift hp hn ha1 i₀, j, hmon,
            (xn1Lift_spec hp hn ha1 i₀).2.2.2.2, (xn1Lift_spec hp hn ha1 i₀).2.1,
            hjpos, hja, ?_⟩
          have hKJ : (fun i => if i = i₀ then
                Ideal.span {(Ideal.Quotient.mk (Ideal.span {xn1Lift hp hn ha1 i})
                  (C (p : ZMod (p ^ a)))) ^ j} else ⊤) =
                (fun i => (I.map (crtCycRHom hp hn ha1)).map (Pi.evalRingHom _ i)) := by
            funext i
            by_cases hi : i = i₀
            · subst hi
              rw [if_pos rfl]
              exact hcomp.symm
            · rw [if_neg hi]
              exact (hi₀top i hi).symm
          have hmapS : (Ideal.span {Ideal.Quotient.mk (Ideal.span {X ^ n - 1}) (xn1Lift hp hn ha1 i₀), Ideal.Quotient.mk (Ideal.span {X ^ n - 1}) (C ((p : ZMod (p ^ a)) ^ j))}).map (crtCycRHom hp hn ha1) = I.map (crtCycRHom hp hn ha1) := by
            rw [map_span_pair_mk_lift hp hn ha1 i₀ j,
              pi_ideal_eq (P := I.map (crtCycRHom hp hn ha1)), hKJ]
          have h1 := congrArg (Ideal.comap (crtCycRHom hp hn ha1)) hmapS
          rw [comap_map_equiv, comap_map_equiv] at h1
          exact h1.symm
        · left
          have hjeq : j = a := le_antisymm hj hja
          have hJa : (I.map (crtCycRHom hp hn ha1)).map
              (Pi.evalRingHom (fun i => GalR (xn1Lift hp hn ha1 i)) i₀) = ⊥ := by
            rw [hcomp, hjeq, mk_C_p_pow_eq_zero hp ha1]
            exact Ideal.span_singleton_eq_bot.mpr rfl
          refine ⟨xn1Lift hp hn ha1 i₀, hmon,
            (xn1Lift_spec hp hn ha1 i₀).2.2.2.2, (xn1Lift_spec hp hn ha1 i₀).2.1, ?_⟩
          have hKJ : (fun i => if i = i₀ then ⊥ else ⊤) =
              (fun i => (I.map (crtCycRHom hp hn ha1)).map (Pi.evalRingHom _ i)) := by
            funext i
            by_cases hi : i = i₀
            · subst hi
              rw [if_pos rfl]
              exact hJa.symm
            · rw [if_neg hi]
              exact (hi₀top i hi).symm
          have hmapS : (Ideal.span {Ideal.Quotient.mk (Ideal.span {X ^ n - 1}) (xn1Lift hp hn ha1 i₀)}).map (crtCycRHom hp hn ha1) = I.map (crtCycRHom hp hn ha1) := by
            rw [map_span_mk_lift hp hn ha1 i₀,
              pi_ideal_eq (P := I.map (crtCycRHom hp hn ha1)), hKJ]
          have h1 := congrArg (Ideal.comap (crtCycRHom hp hn ha1)) hmapS
          rw [comap_map_equiv, comap_map_equiv] at h1
          exact h1.symm
  · rintro (rfl | rfl | ⟨π, hπmon, hπirr, hπdvd, rfl⟩ | ⟨π, i, hπmon, hπirr, hπdvd, hi1, hia, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · right; right
      obtain ⟨i₀, hπeq⟩ := eq_xn1Lift_of_monic_irreducible_dvd hp hn ha1 hπmon hπirr hπdvd
      have hirr_red : Irreducible ((xn1Lift hp hn ha1 i₀).map (zmodPowRed hp ha1)) := by
        rw [(xn1Lift_spec hp hn ha1 i₀).2.2.2.1]
        exact ((mem_xn1Factors hp hn).mp i₀.2).2.1
      have hmap : (Ideal.span {Ideal.Quotient.mk (Ideal.span {X ^ n - 1}) π}).map (crtCycRHom hp hn ha1) =
          Ideal.pi (fun i => if i = i₀ then (⊥ : Ideal (GalR (xn1Lift hp hn ha1 i))) else ⊤) := by
        rw [hπeq, map_span_mk_lift hp hn ha1 i₀]
      have hprim : (Ideal.pi (fun i => if i = i₀ then (⊥ : Ideal (GalR (xn1Lift hp hn ha1 i))) else ⊤)).IsPrimary := by
        rw [isPrimary_pi_iff]
        refine ⟨i₀, ?_, ?_⟩
        · rw [if_pos rfl]
          exact isPrimary_bot hp ha1 (xn1Lift_spec hp hn ha1 i₀).1 hirr_red
        · intro j hj
          rw [if_neg hj]
      have hmapprim : ((Ideal.span {Ideal.Quotient.mk (Ideal.span {X ^ n - 1}) π}).map (crtCycRHom hp hn ha1)).IsPrimary := by
        rw [hmap]
        exact hprim
      exact (isPrimary_map_equiv (crtCycR hp hn ha1)).mp hmapprim
    · right; right
      obtain ⟨i₀, hπeq⟩ := eq_xn1Lift_of_monic_irreducible_dvd hp hn ha1 hπmon hπirr hπdvd
      have hirr_red : Irreducible ((xn1Lift hp hn ha1 i₀).map (zmodPowRed hp ha1)) := by
        rw [(xn1Lift_spec hp hn ha1 i₀).2.2.2.1]
        exact ((mem_xn1Factors hp hn).mp i₀.2).2.1
      have hmap : (Ideal.span {Ideal.Quotient.mk (Ideal.span {X ^ n - 1}) π, Ideal.Quotient.mk (Ideal.span {X ^ n - 1}) (C ((p : ZMod (p ^ a)) ^ i))}).map (crtCycRHom hp hn ha1) =
          Ideal.pi (fun k => if k = i₀ then Ideal.span {(Ideal.Quotient.mk (Ideal.span {xn1Lift hp hn ha1 k}) (C (p : ZMod (p ^ a)))) ^ i} else ⊤) := by
        rw [hπeq, map_span_pair_mk_lift hp hn ha1 i₀ i]
      have hprim : (Ideal.pi (fun k => if k = i₀ then Ideal.span {(Ideal.Quotient.mk (Ideal.span {xn1Lift hp hn ha1 k}) (C (p : ZMod (p ^ a)))) ^ i} else ⊤)).IsPrimary := by
        rw [isPrimary_pi_iff]
        refine ⟨i₀, ?_, ?_⟩
        · rw [if_pos rfl]
          exact isPrimary_span_pow hp ha1 (xn1Lift_spec hp hn ha1 i₀).1 hirr_red hi1
        · intro j hj
          rw [if_neg hj]
      have hmapprim : ((Ideal.span {Ideal.Quotient.mk (Ideal.span {X ^ n - 1}) π, Ideal.Quotient.mk (Ideal.span {X ^ n - 1}) (C ((p : ZMod (p ^ a)) ^ i))}).map (crtCycRHom hp hn ha1)).IsPrimary := by
        rw [hmap]
        exact hprim
      exact (isPrimary_map_equiv (crtCycR hp hn ha1)).mp hmapprim

-- claim_3, finite part: prime ideals with trivial ideals excluded
theorem claim_3_finite : ∀ (p n a : ℕ), p.Prime → 0 < n → 0 < a → ¬ p ∣ n →
    ∀ I : Ideal (CycR p a n), I ≠ ⊥ → I ≠ ⊤ →
      (I.IsPrime ↔
        ∃ π : Polynomial (ZMod (p ^ a)),
          π.Monic ∧ Irreducible π ∧ π ∣ X ^ n - 1 ∧
            I = Ideal.span {Ideal.Quotient.mk _ π, Ideal.Quotient.mk _ (C (p : ZMod (p ^ a)))}) := by
  intro p n a hp hn0 ha hn I hIbot hItop
  have h1 := claim_1_finite p n a hp hn0 ha hn I
  constructor
  · intro hI
    have h := h1.mp (Or.inr (Or.inr hI))
    rcases h with h | h | ⟨π, hπ⟩
    · exact absurd h hIbot
    · exact absurd h hItop
    · exact ⟨π, hπ⟩
  · intro h
    have h2 : I = ⊥ ∨ I = ⊤ ∨ I.IsPrime := h1.mpr (Or.inr (Or.inr h))
    rcases h2 with h | h | h
    · exact absurd h hIbot
    · exact absurd h hItop
    · exact h


-- W157 p-adic quotient facts, copied in part from padic_quotient_local.lean.
-- Left out: the unit lemma for 1 + p w (name taken in the base) and the
-- local ring instance (not used below).

theorem algebraMap_mk {R : Type*} [CommRing R] {I : Ideal (Polynomial R)} (r : R) :
    algebraMap R (Polynomial R ⧸ I) r = Ideal.Quotient.mk I (C r) := rfl

theorem det_lmul_map_of_basis {R k : Type*} [CommRing R] [CommRing k] (f : R →+* k)
    {S : Type*} [CommRing S] [Algebra R S] {Sbar : Type*} [CommRing Sbar] [Algebra k Sbar]
    {n : ℕ} (b : Module.Basis (Fin n) R S) (bbar : Module.Basis (Fin n) k Sbar)
    (φ : S →+* Sbar)
    (hbasis : ∀ i, φ (b i) = bbar i)
    (hsmul : ∀ (r : R) (y : S), φ (r • y) = f r • φ y)
    (x : S) :
    f (LinearMap.det (Algebra.lmul R S x)) =
      LinearMap.det (Algebra.lmul k Sbar (φ x)) := by
  have hsum : ∀ y : S, φ y = ∑ j : Fin n, f ((b.repr y) j) • bbar j := by
    intro y
    conv_lhs => rw [← Module.Basis.sum_repr b y]
    simp only [map_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [hsmul, hbasis]
  have hrepr : ∀ (y : S) (i : Fin n), (bbar.repr (φ y)) i = f ((b.repr y) i) := by
    intro y i
    rw [hsum y]
    exact congrFun (Module.Basis.repr_sum_self bbar (fun j => f ((b.repr y) j))) i
  have hmat : (LinearMap.toMatrix b b (Algebra.lmul R S x)).map f =
      LinearMap.toMatrix bbar bbar (Algebra.lmul k Sbar (φ x)) := by
    ext i j
    simp only [Matrix.map_apply, LinearMap.toMatrix_apply]
    show f ((b.repr (x * b j)) i) = (bbar.repr (φ x * bbar j)) i
    have e : φ x * bbar j = φ (x * b j) := by rw [← hbasis j, ← map_mul]
    rw [e]
    exact (hrepr _ _).symm
  rw [← LinearMap.det_toMatrix b, ← LinearMap.det_toMatrix bbar, RingHom.map_det]
  show ((LinearMap.toMatrix b b (Algebra.lmul R S x)).map f).det = _
  rw [hmat]

theorem redQuot_kernel {p : ℕ} [Fact p.Prime] {π : Polynomial (PadicInt p)} :
    ∀ a ∈ Ideal.span {π},
      ((Ideal.Quotient.mk (Ideal.span {π.map padicRed})).comp
        (Polynomial.mapRingHom padicRed)) a = 0 := by
  intro a ha
  rw [Ideal.mem_span_singleton] at ha
  obtain ⟨c, rfl⟩ := ha
  simp

noncomputable def redQuot {p : ℕ} [Fact p.Prime] {π : Polynomial (PadicInt p)} :
    Polynomial (PadicInt p) ⧸ Ideal.span {π} →+*
      Polynomial (ZMod p) ⧸ Ideal.span {π.map padicRed} :=
  Ideal.Quotient.lift (Ideal.span {π})
    ((Ideal.Quotient.mk (Ideal.span {π.map padicRed})).comp (Polynomial.mapRingHom padicRed))
    redQuot_kernel

theorem redQuot_mk {p : ℕ} [Fact p.Prime] {π : Polynomial (PadicInt p)}
    (F : Polynomial (PadicInt p)) :
    redQuot (Ideal.Quotient.mk (Ideal.span {π}) F) =
      Ideal.Quotient.mk (Ideal.span {π.map padicRed}) (F.map padicRed) := rfl

theorem det_lmul_map {p : ℕ} [Fact p.Prime] {π : Polynomial (PadicInt p)}
    (hπmon : π.Monic) (x : Polynomial (PadicInt p) ⧸ Ideal.span {π}) :
    padicRed (LinearMap.det (Algebra.lmul (PadicInt p)
        (Polynomial (PadicInt p) ⧸ Ideal.span {π}) x)) =
      LinearMap.det (Algebra.lmul (ZMod p)
        (Polynomial (ZMod p) ⧸ Ideal.span {π.map padicRed}) (redQuot x)) := by
  have hπbarmon : (π.map padicRed).Monic := hπmon.map padicRed
  have hdeg : (π.map padicRed).natDegree = π.natDegree := hπmon.natDegree_map padicRed
  have hgen : redQuot (AdjoinRoot.powerBasis' hπmon).gen =
      (AdjoinRoot.powerBasis' hπbarmon).gen := by
    have h1 : (AdjoinRoot.powerBasis' hπmon).gen = AdjoinRoot.root π := rfl
    have h2 : (AdjoinRoot.powerBasis' hπbarmon).gen = AdjoinRoot.root (π.map padicRed) := rfl
    rw [h1, h2]
    show redQuot (Ideal.Quotient.mk (Ideal.span {π}) X) =
      Ideal.Quotient.mk (Ideal.span {π.map padicRed}) X
    rw [redQuot_mk, Polynomial.map_X]
  have hbasis : ∀ i : Fin π.natDegree,
      redQuot ((AdjoinRoot.powerBasis' hπmon).basis i) =
        ((AdjoinRoot.powerBasis' hπbarmon).basis.reindex (finCongr hdeg)) i := by
    intro i
    have e1 : (AdjoinRoot.powerBasis' hπmon).basis i =
        (AdjoinRoot.powerBasis' hπmon).gen ^ (i : ℕ) :=
      PowerBasis.basis_eq_pow (AdjoinRoot.powerBasis' hπmon) i
    have e2 : ((AdjoinRoot.powerBasis' hπbarmon).basis.reindex (finCongr hdeg)) i =
        (AdjoinRoot.powerBasis' hπbarmon).gen ^ (i : ℕ) := by
      rw [Module.Basis.reindex_apply, PowerBasis.basis_eq_pow]
      congr 1
    rw [e1, e2, ← hgen]
    exact map_pow redQuot _ _
  have hsmul : ∀ (r : PadicInt p) (z : Polynomial (PadicInt p) ⧸ Ideal.span {π}),
      redQuot (r • z) = padicRed r • redQuot z := by
    intro r z
    have h1 : r • z =
        algebraMap (PadicInt p) (Polynomial (PadicInt p) ⧸ Ideal.span {π}) r * z :=
      Algebra.smul_def r z
    have h2 : padicRed r • redQuot z =
        algebraMap (ZMod p) (Polynomial (ZMod p) ⧸ Ideal.span {π.map padicRed})
          (padicRed r) * redQuot z :=
      Algebra.smul_def (padicRed r) (redQuot z)
    rw [h1, map_mul, h2, algebraMap_mk, algebraMap_mk]
    congr 1
    rw [redQuot_mk, Polynomial.map_C]
  exact det_lmul_map_of_basis padicRed (AdjoinRoot.powerBasis' hπmon).basis
    ((AdjoinRoot.powerBasis' hπbarmon).basis.reindex (finCongr hdeg))
    redQuot hbasis hsmul x

theorem padicRed_natCast_p {p : ℕ} [Fact p.Prime] :
    padicRed ((p : ℕ) : PadicInt p) = 0 := by simp [padicRed]

theorem padicRed_eq_zero_iff_dvd {p : ℕ} [Fact p.Prime] (c : PadicInt p) :
    padicRed c = 0 ↔ (p : PadicInt p) ∣ c := by
  constructor
  · intro h
    have h1 : ¬ IsUnit c := by
      intro hu
      have hu0 : IsUnit (padicRed c) := hu.map padicRed
      rw [h] at hu0
      exact absurd hu0 (by simp)
    have h2 : c ∈ IsLocalRing.maximalIdeal (PadicInt p) := by
      rw [IsLocalRing.mem_maximalIdeal]
      exact h1
    rw [PadicInt.maximalIdeal_eq_span_p] at h2
    exact Ideal.mem_span_singleton.mp h2
  · intro h
    obtain ⟨d, rfl⟩ := h
    rw [map_mul, padicRed_natCast_p, zero_mul]

theorem padicRed_surj {p : ℕ} [Fact p.Prime] : Function.Surjective (padicRed (p := p)) := by
  intro a
  refine ⟨((a.val : ℤ) : PadicInt p), ?_⟩
  simp [padicRed]

theorem isUnit_of_isUnit_lmul {p : ℕ} [Fact p.Prime] {π : Polynomial (PadicInt p)}
    (x : Polynomial (PadicInt p) ⧸ Ideal.span {π})
    (h : IsUnit (Algebra.lmul (PadicInt p) (Polynomial (PadicInt p) ⧸ Ideal.span {π}) x)) :
    IsUnit x := by
  obtain ⟨u, hu⟩ := h
  set g : Module.End (PadicInt p) (Polynomial (PadicInt p) ⧸ Ideal.span {π}) := ↑u⁻¹ with hg
  have e1 : x * (g 1) = 1 := by
    have h1 := LinearMap.congr_fun u.mul_inv 1
    simp only [mul_apply_eq_comp] at h1
    rw [hu] at h1
    exact h1
  exact ⟨⟨x, g 1, e1, by rw [mul_comm]; exact e1⟩, rfl⟩

theorem isUnit_of_red_ne_zero {p : ℕ} [Fact p.Prime] {π : Polynomial (PadicInt p)}
    (hπmon : π.Monic) (hπirr : Irreducible (π.map padicRed))
    (x : Polynomial (PadicInt p) ⧸ Ideal.span {π}) (hx : redQuot x ≠ 0) :
    IsUnit x := by
  obtain ⟨F, rfl⟩ := Ideal.Quotient.mk_surjective x
  have hndvd : ¬ (π.map padicRed) ∣ (F.map padicRed) := by
    intro hdvd
    apply hx
    rw [redQuot_mk, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_span_singleton.mpr hdvd
  have hcop : IsCoprime (F.map padicRed) (π.map padicRed) :=
    ((hπirr.coprime_iff_not_dvd).mpr hndvd).symm
  obtain ⟨u, v, huv⟩ := hcop
  have key : Ideal.Quotient.mk (Ideal.span {π.map padicRed}) u *
      redQuot (Ideal.Quotient.mk (Ideal.span {π}) F) = 1 := by
    rw [redQuot_mk, ← map_mul]
    have e : u * F.map padicRed = 1 - v * π.map padicRed := by
      rw [eq_sub_iff_add_eq]
      exact huv
    rw [e, map_sub, map_mul, map_one]
    have hπ0 : Ideal.Quotient.mk (Ideal.span {π.map padicRed}) (π.map padicRed) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
    rw [hπ0, mul_zero, sub_zero]
  have hu : IsUnit (redQuot (Ideal.Quotient.mk (Ideal.span {π}) F)) :=
    ⟨⟨redQuot (Ideal.Quotient.mk (Ideal.span {π}) F),
      Ideal.Quotient.mk (Ideal.span {π.map padicRed}) u,
      by rw [mul_comm]; exact key, key⟩, rfl⟩
  have hfree2 : Module.Free (ZMod p) (Polynomial (ZMod p) ⧸ Ideal.span {π.map padicRed}) :=
    Module.Free.of_basis ((AdjoinRoot.powerBasis' (hπmon.map padicRed)).basis.reindex
      (finCongr (hπmon.natDegree_map padicRed)))
  have hfin2 : Module.Finite (ZMod p) (Polynomial (ZMod p) ⧸ Ideal.span {π.map padicRed}) :=
    Module.Finite.of_basis ((AdjoinRoot.powerBasis' (hπmon.map padicRed)).basis.reindex
      (finCongr (hπmon.natDegree_map padicRed)))
  have hdetu : IsUnit (LinearMap.det (Algebra.lmul (ZMod p)
      (Polynomial (ZMod p) ⧸ Ideal.span {π.map padicRed})
      (redQuot (Ideal.Quotient.mk (Ideal.span {π}) F)))) := by
    rw [← LinearMap.isUnit_iff_isUnit_det]
    exact IsUnit.map (Algebra.lmul (ZMod p)
      (Polynomial (ZMod p) ⧸ Ideal.span {π.map padicRed})) hu
  have hdetu2 : IsUnit (padicRed (LinearMap.det (Algebra.lmul (PadicInt p)
      (Polynomial (PadicInt p) ⧸ Ideal.span {π})
      (Ideal.Quotient.mk (Ideal.span {π}) F)))) := by
    rw [det_lmul_map hπmon]
    exact hdetu
  have hdet : IsUnit (LinearMap.det (Algebra.lmul (PadicInt p)
      (Polynomial (PadicInt p) ⧸ Ideal.span {π})
      (Ideal.Quotient.mk (Ideal.span {π}) F))) := by
    have hne : padicRed (LinearMap.det (Algebra.lmul (PadicInt p)
        (Polynomial (PadicInt p) ⧸ Ideal.span {π})
        (Ideal.Quotient.mk (Ideal.span {π}) F))) ≠ 0 := by
      intro h0
      rw [h0] at hdetu2
      exact absurd hdetu2 (by simp)
    have hnotmem : LinearMap.det (Algebra.lmul (PadicInt p)
        (Polynomial (PadicInt p) ⧸ Ideal.span {π})
        (Ideal.Quotient.mk (Ideal.span {π}) F)) ∉
          IsLocalRing.maximalIdeal (PadicInt p) := by
      rw [PadicInt.maximalIdeal_eq_span_p]
      intro hmem
      obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp hmem
      apply hne
      rw [hc, map_mul, padicRed_natCast_p, zero_mul]
    exact IsLocalRing.notMem_maximalIdeal.mp hnotmem
  have hfree : Module.Free (PadicInt p) (Polynomial (PadicInt p) ⧸ Ideal.span {π}) :=
    Module.Free.of_basis (AdjoinRoot.powerBasis' hπmon).basis
  have hfin : Module.Finite (PadicInt p) (Polynomial (PadicInt p) ⧸ Ideal.span {π}) :=
    Module.Finite.of_basis (AdjoinRoot.powerBasis' hπmon).basis
  have hlmul : IsUnit (Algebra.lmul (PadicInt p)
      (Polynomial (PadicInt p) ⧸ Ideal.span {π})
      (Ideal.Quotient.mk (Ideal.span {π}) F)) := by
    rw [LinearMap.isUnit_iff_isUnit_det]
    exact hdet
  exact isUnit_of_isUnit_lmul _ hlmul

theorem one_ne_zero_sbar {p : ℕ} [Fact p.Prime] {π : Polynomial (PadicInt p)}
    (hπirr : Irreducible (π.map padicRed)) :
    (1 : Polynomial (ZMod p) ⧸ Ideal.span {π.map padicRed}) ≠ 0 := by
  intro h10
  have hmem : (1 : Polynomial (ZMod p)) ∈ Ideal.span {π.map padicRed} := by
    have h10' : Ideal.Quotient.mk (Ideal.span {π.map padicRed})
        (1 : Polynomial (ZMod p)) = 0 := by
      simpa using h10
    exact Ideal.Quotient.eq_zero_iff_mem.mp h10'
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp hmem
  have hu : IsUnit (π.map padicRed) :=
    ⟨⟨π.map padicRed, c, hc.symm, by rw [mul_comm]; exact hc.symm⟩, rfl⟩
  exact hπirr.not_isUnit hu

theorem red_ne_zero_of_isUnit {p : ℕ} [Fact p.Prime] {π : Polynomial (PadicInt p)}
    (hπmon : π.Monic) (hπirr : Irreducible (π.map padicRed))
    (x : Polynomial (PadicInt p) ⧸ Ideal.span {π}) (hx : IsUnit x) :
    redQuot x ≠ 0 := by
  intro h0
  have hu : IsUnit (redQuot x) := IsUnit.map redQuot hx
  rw [h0] at hu
  obtain ⟨u, huu⟩ := hu
  have h1 : (1 : Polynomial (ZMod p) ⧸ Ideal.span {π.map padicRed}) = 0 := by
    have e := Units.inv_mul u
    rw [huu, mul_zero] at e
    exact e.symm
  exact one_ne_zero_sbar hπirr h1


theorem mem_span_mk_C_p_of_not_isUnit {p : ℕ} [Fact p.Prime] {π : Polynomial (PadicInt p)}
    (hπmon : π.Monic) (hπirr : Irreducible (π.map padicRed))
    {x : Polynomial (PadicInt p) ⧸ Ideal.span {π}} (h : ¬ IsUnit x) :
    x ∈ Ideal.span {Ideal.Quotient.mk (Ideal.span {π}) (C (p : PadicInt p))} := by
  have h0 : redQuot x = 0 := by
    by_contra hne
    exact h (isUnit_of_red_ne_zero hπmon hπirr x hne)
  obtain ⟨F, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [redQuot_mk] at h0
  have hmem : F.map padicRed ∈ Ideal.span {π.map padicRed} :=
    Ideal.Quotient.eq_zero_iff_mem.mp h0
  obtain ⟨Qbar, hQbar⟩ := Ideal.mem_span_singleton.mp hmem
  obtain ⟨Q, hQ⟩ := Polynomial.map_surjective (padicRed (p := p)) padicRed_surj Qbar
  have hFQ : (F - π * Q).map padicRed = 0 := by
    rw [Polynomial.map_sub, Polynomial.map_mul, hQ, hQbar, sub_self]
  have hdvd : C (p : PadicInt p) ∣ (F - π * Q) := by
    rw [Polynomial.C_dvd_iff_dvd_coeff]
    intro i
    have hci : padicRed ((F - π * Q).coeff i) = 0 := by
      have hci2 := congrArg (fun G : Polynomial (ZMod p) => G.coeff i) hFQ
      rw [Polynomial.coeff_map, Polynomial.coeff_zero] at hci2
      exact hci2
    exact (padicRed_eq_zero_iff_dvd _).mp hci
  obtain ⟨E, hE⟩ := hdvd
  have hF : F = C (p : PadicInt p) * E + π * Q := sub_eq_iff_eq_add.mp hE
  have hπ0 : Ideal.Quotient.mk (Ideal.span {π}) (π * Q) = 0 := by
    rw [Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_span_singleton.mpr ⟨Q, rfl⟩
  rw [hF, map_add, hπ0, add_zero, map_mul]
  exact Ideal.mem_span_singleton.mpr ⟨Ideal.Quotient.mk (Ideal.span {π}) E, rfl⟩

theorem isMaximal_span_mk_C_p {p : ℕ} [Fact p.Prime] {π : Polynomial (PadicInt p)}
    (hπmon : π.Monic) (hπirr : Irreducible (π.map padicRed)) :
    (Ideal.span {Ideal.Quotient.mk (Ideal.span {π}) (C (p : PadicInt p))}).IsMaximal := by
  rw [Ideal.isMaximal_iff]
  refine ⟨?_, ?_⟩
  · intro h1
    obtain ⟨w, hw⟩ := Ideal.mem_span_singleton.mp h1
    have hu : IsUnit (Ideal.Quotient.mk (Ideal.span {π}) (C (p : PadicInt p))) :=
      ⟨⟨_, w, hw.symm, by rw [mul_comm]; exact hw.symm⟩, rfl⟩
    have hne := red_ne_zero_of_isUnit hπmon hπirr _ hu
    have h0 : redQuot (Ideal.Quotient.mk (Ideal.span {π}) (C (p : PadicInt p))) = 0 := by
      rw [redQuot_mk, Polynomial.map_C, padicRed_natCast_p, map_zero, map_zero]
    exact hne h0
  · intro J x hle hxmem hxJ
    have hu : IsUnit x := by
      by_contra hnot
      exact hxmem (mem_span_mk_C_p_of_not_isUnit hπmon hπirr hnot)
    obtain ⟨u, huu⟩ := hu
    have h2 := J.mul_mem_left (↑u⁻¹ : Polynomial (PadicInt p) ⧸ Ideal.span {π}) hxJ
    rw [← huu, Units.inv_mul u] at h2
    exact h2

theorem padic_quotient_isDomain {p : ℕ} [Fact p.Prime] {π : Polynomial (PadicInt p)}
    (hπ : Irreducible π) :
    IsDomain (Polynomial (PadicInt p) ⧸ Ideal.span {π}) := by
  have hprime : Prime π := hπ.prime
  have hI : (Ideal.span {π} : Ideal (Polynomial (PadicInt p))).IsPrime := by
    rw [Ideal.span_singleton_prime hπ.ne_zero]
    exact hprime
  exact Ideal.Quotient.isDomain _

theorem padic_quotient_bot_isPrime {p : ℕ} [Fact p.Prime] {π : Polynomial (PadicInt p)}
    (hπ : Irreducible π) :
    (⊥ : Ideal (Polynomial (PadicInt p) ⧸ Ideal.span {π})).IsPrime := by
  have hdom : IsDomain (Polynomial (PadicInt p) ⧸ Ideal.span {π}) := padic_quotient_isDomain hπ
  constructor
  · intro htop
    have : (1 : Polynomial (PadicInt p) ⧸ Ideal.span {π}) = 0 := by
      have h1 : (1 : Polynomial (PadicInt p) ⧸ Ideal.span {π}) ∈ (⊥ : Ideal _) := by
        rw [htop]; trivial
      exact (Ideal.mem_bot).mp h1
    exact one_ne_zero this
  · intro x y hxy
    exact eq_zero_or_eq_zero_of_mul_eq_zero hxy


theorem exists_pow_mul_unit_of_ne_zero {p : ℕ} [Fact p.Prime] {π : Polynomial (PadicInt p)}
    (hπmon : π.Monic) (hπirr : Irreducible (π.map padicRed))
    {x : Polynomial (PadicInt p) ⧸ Ideal.span {π}} (hx : x ≠ 0) :
    ∃ j : ℕ, ∃ u : Polynomial (PadicInt p) ⧸ Ideal.span {π},
      IsUnit u ∧
        x = (Ideal.Quotient.mk (Ideal.span {π}) (C (p : PadicInt p)))^j * u := by
  have hp : p.Prime := Fact.out
  have hπ : Irreducible π :=
    Polynomial.Monic.irreducible_of_irreducible_map padicRed π hπmon hπirr
  have hp0 : (p : PadicInt p) ≠ 0 := by exact_mod_cast hp.ne_zero
  obtain ⟨F₀, rfl⟩ := Ideal.Quotient.mk_surjective x
  have hmk : Ideal.Quotient.mk (Ideal.span {π}) F₀ =
      Ideal.Quotient.mk (Ideal.span {π}) (F₀ %ₘ π) := by
    conv_lhs => rw [← Polynomial.modByMonic_add_div F₀ π]
    rw [map_add]
    have hπ0 : Ideal.Quotient.mk (Ideal.span {π}) (π * (F₀ /ₘ π)) = 0 := by
      rw [map_mul, Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self π),
        zero_mul]
    rw [hπ0, add_zero]
  set F := F₀ %ₘ π with hF
  have hFne : F ≠ 0 := by
    intro hF0
    apply hx
    rw [hmk, hF0]
    exact map_zero _
  have hπne1 : π ≠ 1 := by
    intro h
    exact hπ.not_isUnit (by rw [h]; exact isUnit_one)
  have hdeg : F.natDegree < π.natDegree := by
    rw [hF]
    exact Polynomial.natDegree_modByMonic_lt F₀ hπmon hπne1
  have hsupp : F.support.Nonempty := Polynomial.support_nonempty.mpr hFne
  set V := F.support.image (fun i => (F.coeff i).valuation) with hV
  have hVne : V.Nonempty := by
    rw [hV]
    exact Finset.Nonempty.image hsupp _
  set j := Finset.min' V hVne with hj
  have hj_le : ∀ i ∈ F.support, j ≤ (F.coeff i).valuation := by
    intro i hi
    have hmem : (F.coeff i).valuation ∈ V := by
      rw [hV]
      exact Finset.mem_image.mpr ⟨i, hi, rfl⟩
    exact Finset.min'_le V _ hmem
  obtain ⟨i0, hi0supp, hi0val⟩ : ∃ i0 ∈ F.support, (F.coeff i0).valuation = j := by
    have hmem : j ∈ V := Finset.min'_mem V hVne
    rw [hV] at hmem
    obtain ⟨i0, hi0, hval⟩ := Finset.mem_image.mp hmem
    exact ⟨i0, hi0, hval⟩
  have hi0ne : F.coeff i0 ≠ 0 := Polynomial.mem_support_iff.mp hi0supp
  have hdvd : ∀ i, (p : PadicInt p)^j ∣ F.coeff i := by
    intro i
    by_cases hi : i ∈ F.support
    · have hci : F.coeff i ≠ 0 := Polynomial.mem_support_iff.mp hi
      have hle := hj_le i hi
      have hmem : F.coeff i ∈ Ideal.span {((p : PadicInt p))^j} :=
        (PadicInt.mem_span_pow_iff_le_valuation _ hci j).mpr hle
      exact Ideal.mem_span_singleton.mp hmem
    · rw [Polynomial.notMem_support_iff.mp hi]
      exact dvd_zero _
  have hCF : C ((p : PadicInt p)^j) ∣ F := by
    rw [Polynomial.C_dvd_iff_dvd_coeff]
    intro i
    exact hdvd i
  obtain ⟨G, hG⟩ := hCF
  have hGne : G ≠ 0 := by
    intro hG0
    apply hFne
    rw [hG, hG0, mul_zero]
  have hdegG : G.natDegree < π.natDegree := by
    have h1 : F.natDegree = G.natDegree := by
      rw [hG, Polynomial.natDegree_mul (C_ne_zero.mpr (pow_ne_zero j hp0)) hGne,
        Polynomial.natDegree_C, zero_add]
    rw [h1] at hdeg
    exact hdeg
  have hGcoeff : (G.map padicRed).coeff i0 ≠ 0 := by
    rw [Polynomial.coeff_map]
    intro h0
    have hdvdG : (p : PadicInt p) ∣ G.coeff i0 := (padicRed_eq_zero_iff_dvd _).mp h0
    have hFcoeff : F.coeff i0 = (p : PadicInt p)^j * G.coeff i0 := by
      have hcc := congrArg (fun H : Polynomial (PadicInt p) => H.coeff i0) hG
      rw [Polynomial.coeff_C_mul] at hcc
      exact hcc
    have hGne0 : G.coeff i0 ≠ 0 := by
      intro h0
      apply hi0ne
      rw [hFcoeff, h0, mul_zero]
    have hval : (F.coeff i0).valuation = j + (G.coeff i0).valuation := by
      rw [hFcoeff, PadicInt.valuation_mul (pow_ne_zero j hp0) hGne0,
        PadicInt.valuation_pow, PadicInt.valuation_p, mul_one]
    have hle1 : 1 ≤ (G.coeff i0).valuation := by
      have hmem := Ideal.mem_span_singleton.mpr hdvdG
      rw [← pow_one (p : PadicInt p)] at hmem
      exact (PadicInt.mem_span_pow_iff_le_valuation _ hGne0 1).mp hmem
    rw [hi0val] at hval
    omega
  have hGbarne : G.map padicRed ≠ 0 := by
    intro h0
    have hcc := hGcoeff
    rw [h0] at hcc
    simp at hcc
  have hndvd : ¬ (π.map padicRed) ∣ (G.map padicRed) := by
    intro hdvdG
    have hle := Polynomial.natDegree_le_of_dvd hdvdG hGbarne
    have hdegbar : (π.map padicRed).natDegree = π.natDegree := hπmon.natDegree_map padicRed
    have hle2 : (G.map padicRed).natDegree < π.natDegree :=
      lt_of_le_of_lt Polynomial.natDegree_map_le hdegG
    omega
  have hu : IsUnit (Ideal.Quotient.mk (Ideal.span {π}) G) := by
    apply isUnit_of_red_ne_zero hπmon hπirr
    rw [redQuot_mk]
    intro h0
    have hmem : G.map padicRed ∈ Ideal.span {π.map padicRed} :=
      Ideal.Quotient.eq_zero_iff_mem.mp h0
    exact hndvd (Ideal.mem_span_singleton.mp hmem)
  refine ⟨j, Ideal.Quotient.mk (Ideal.span {π}) G, hu, ?_⟩
  rw [hmk, hG, map_mul, ← map_pow, ← map_pow]

theorem eq_span_pow_or_bot_of_ideal {p : ℕ} [Fact p.Prime] {π : Polynomial (PadicInt p)}
    (hπmon : π.Monic) (hπirr : Irreducible (π.map padicRed))
    (I : Ideal (Polynomial (PadicInt p) ⧸ Ideal.span {π})) :
    I = ⊥ ∨ ∃ j : ℕ,
      I = Ideal.span {(Ideal.Quotient.mk (Ideal.span {π}) (C (p : PadicInt p)))^j} := by
  by_cases hI : I = ⊥
  · exact Or.inl hI
  · right
    obtain ⟨x, hxI, hx0⟩ : ∃ x ∈ I, x ≠ 0 := by
      by_contra h
      apply hI
      rw [eq_bot_iff]
      intro y hy
      by_contra hy0
      exact h ⟨y, hy, hy0⟩
    obtain ⟨j, u, hu, hxu⟩ := exists_pow_mul_unit_of_ne_zero hπmon hπirr hx0
    have hmem : (Ideal.Quotient.mk (Ideal.span {π}) (C (p : PadicInt p)))^j ∈ I := by
      obtain ⟨u', hu'⟩ := hu
      have h1 : (↑u' : Polynomial (PadicInt p) ⧸ Ideal.span {π}) * u'.inv = 1 :=
        Units.mul_inv u'
      have e : (Ideal.Quotient.mk (Ideal.span {π}) (C (p : PadicInt p)))^j =
          x * u'.inv := by
        rw [hxu, ← hu', mul_assoc, h1, mul_one]
      rw [e]
      exact I.mul_mem_right _ hxI
    set T := {k : ℕ |
      (Ideal.Quotient.mk (Ideal.span {π}) (C (p : PadicInt p)))^k ∈ I} with hT
    have hTne : T.Nonempty := ⟨j, hmem⟩
    set j₀ := sInf T with hj₀
    have hj₀mem : j₀ ∈ T := Nat.sInf_mem hTne
    refine ⟨j₀, ?_⟩
    apply le_antisymm
    · intro y hy
      by_cases hy0 : y = 0
      · rw [hy0]
        exact Ideal.zero_mem _
      · obtain ⟨k, v, hv, hyv⟩ := exists_pow_mul_unit_of_ne_zero hπmon hπirr hy0
        have hkmem : (Ideal.Quotient.mk (Ideal.span {π}) (C (p : PadicInt p)))^k ∈ I := by
          obtain ⟨v', hv'⟩ := hv
          have h1 : (↑v' : Polynomial (PadicInt p) ⧸ Ideal.span {π}) * v'.inv = 1 :=
            Units.mul_inv v'
          have e : (Ideal.Quotient.mk (Ideal.span {π}) (C (p : PadicInt p)))^k =
              y * v'.inv := by
            rw [hyv, ← hv', mul_assoc, h1, mul_one]
          rw [e]
          exact I.mul_mem_right _ hy
        have hk : j₀ ≤ k := Nat.sInf_le hkmem
        have hkk : k = j₀ + (k - j₀) := (Nat.add_sub_cancel' hk).symm
        rw [hyv, hkk, pow_add, mul_assoc]
        exact Ideal.mem_span_singleton.mpr
          ⟨(Ideal.Quotient.mk (Ideal.span {π}) (C (p : PadicInt p)))^(k - j₀) * v, rfl⟩
    · rw [Ideal.span_singleton_le_iff_mem]
      exact hj₀mem

-- Part 5: p-adic lifts and CRT, new in W168.
-- The cyclotomic ring over PadicInt p splits as a product of the
-- quotient rings by the Hensel lifts of the mod-p factors.

-- CycRinf is Audit.A5816.CycRinf (imported above).

-- every mod-p factor of X^n - 1 has a Hensel lift to PadicInt p:
-- monic, irreducible, reducing to the factor, dividing X^n - 1.
theorem xn1_padic_lift_exists {p n : ℕ} [Fact p.Prime] (hp : p.Prime) (hn : ¬ p ∣ n)
    (f : ↥(xn1Factors (p := p) (n := n))) :
    ∃ G H : Polynomial (PadicInt p), G.Monic ∧ H.Monic ∧
      G.map padicRed = (f : Polynomial (ZMod p)) ∧
      G * H = X ^ n - 1 ∧ Irreducible G ∧
      G.natDegree = (f : Polynomial (ZMod p)).natDegree := by
  have hf := (mem_xn1Factors hp hn).mp f.2
  obtain ⟨hfmon, hfir, hfdvd⟩ := hf
  obtain ⟨h₀p, h₀pmon, hh, hdeg, hcop⟩ := xn1_complementary hn hfmon hfir hfdvd
  obtain ⟨g₀, h₀, hg₀mon, hh₀mon, hg₀map, hh₀map, hg₀nat, hh₀nat, hfnat, hcop', hfh⟩ :=
    xn1_lift_input hp hn hfmon h₀pmon hh hdeg hcop
  have hfZ : (X ^ n - 1 : Polynomial ℤ).Monic := by
    have h1 : 1 ≤ n := by
      rcases Nat.eq_zero_or_pos n with h | h
      · subst h
        exact absurd (dvd_zero p) hn
      · exact h
    have h := Polynomial.monic_X_pow_sub (p := (1 : Polynomial ℤ)) (n := n)
      (by rw [degree_one]; exact_mod_cast h1)
    simpa using h
  obtain ⟨G, H, Glim, Hlim, -, -, -, hGmon, hHmon, hGnat, hHnat, hGred, hHred, hprod,
    hGirr, -, -⟩ :=
    padic_limit hp (f := X ^ n - 1) (g₀ := g₀) (h₀ := h₀) hfZ hg₀mon hh₀mon hfnat hcop'
      hfh (by rw [hg₀map]; exact hfir)
  refine ⟨Glim, Hlim, hGmon, hHmon, ?_, ?_, hGirr, ?_⟩
  · rw [hGred, hg₀map]
  · rw [hprod]
    simp
  · rw [hGnat, hg₀nat]

-- the Hensel lift of a mod-p factor, chosen once and for all
noncomputable def xn1PadicLift {p n : ℕ} [Fact p.Prime] (hp : p.Prime) (hn : ¬ p ∣ n)
    (f : ↥(xn1Factors (p := p) (n := n))) : Polynomial (PadicInt p) :=
  Classical.choose (xn1_padic_lift_exists hp hn f)

theorem xn1PadicLift_spec {p n : ℕ} [Fact p.Prime] (hp : p.Prime) (hn : ¬ p ∣ n)
    (f : ↥(xn1Factors (p := p) (n := n))) :
    (xn1PadicLift hp hn f).Monic ∧
      (xn1PadicLift hp hn f).map padicRed = (f : Polynomial (ZMod p)) ∧
      (∃ H : Polynomial (PadicInt p), (xn1PadicLift hp hn f) * H = X ^ n - 1) ∧
      Irreducible (xn1PadicLift hp hn f) ∧
      (xn1PadicLift hp hn f).natDegree = (f : Polynomial (ZMod p)).natDegree := by
  have h := Classical.choose_spec (xn1_padic_lift_exists hp hn f)
  obtain ⟨H, hGmon, hHmon, hGred, hprod, hGirr, hGnat⟩ := h
  exact ⟨hGmon, hGred, ⟨H, hprod⟩, hGirr, hGnat⟩

theorem xn1PadicLift_dvd {p n : ℕ} [Fact p.Prime] (hp : p.Prime) (hn : ¬ p ∣ n)
    (f : ↥(xn1Factors (p := p) (n := n))) :
    xn1PadicLift hp hn f ∣ X ^ n - 1 := by
  obtain ⟨H, hH⟩ := (xn1PadicLift_spec hp hn f).2.2.1
  exact ⟨H, hH.symm⟩

-- distinct Hensel lifts are coprime: the class of one lift is a unit in
-- the quotient by another, since its mod-p reduction is nonzero there.
theorem xn1PadicLift_coprime {p n : ℕ} [Fact p.Prime] (hp : p.Prime) (hn : ¬ p ∣ n)
    {i j : ↥(xn1Factors (p := p) (n := n))} (hij : i ≠ j) :
    IsCoprime (xn1PadicLift hp hn i) (xn1PadicLift hp hn j) := by
  have hi := (mem_xn1Factors hp hn).mp i.2
  have hj := (mem_xn1Factors hp hn).mp j.2
  have hij' : (i : Polynomial (ZMod p)) ≠ (j : Polynomial (ZMod p)) := by
    intro heq
    exact hij (Subtype.ext heq)
  have hndvd : ¬ (i : Polynomial (ZMod p)) ∣ (j : Polynomial (ZMod p)) := by
    intro hdvd
    have hassoc := Irreducible.associated_of_dvd hi.2.1 hj.2.1 hdvd
    have heq := Polynomial.eq_of_monic_of_associated hi.1 hj.1 hassoc
    exact hij' heq
  have hunit : IsUnit (Ideal.Quotient.mk (Ideal.span {xn1PadicLift hp hn i})
      (xn1PadicLift hp hn j)) := by
    apply isUnit_of_red_ne_zero (xn1PadicLift_spec hp hn i).1
    · rw [(xn1PadicLift_spec hp hn i).2.1]
      exact hi.2.1
    · rw [redQuot_mk]
      intro h0
      have hmem : (xn1PadicLift hp hn j).map padicRed ∈
          Ideal.span {(xn1PadicLift hp hn i).map padicRed} :=
        Ideal.Quotient.eq_zero_iff_mem.mp h0
      rw [(xn1PadicLift_spec hp hn i).2.1, (xn1PadicLift_spec hp hn j).2.1] at hmem
      exact hndvd (Ideal.mem_span_singleton.mp hmem)
  obtain ⟨u, hu⟩ := hunit
  obtain ⟨Q, hQ⟩ := Ideal.Quotient.mk_surjective
    (↑u⁻¹ : Polynomial (PadicInt p) ⧸ Ideal.span {xn1PadicLift hp hn i})
  have h1 : Ideal.Quotient.mk (Ideal.span {xn1PadicLift hp hn i})
      (xn1PadicLift hp hn j * Q) = 1 := by
    rw [map_mul, hQ, ← hu]
    exact Units.mul_inv u
  have hmem : xn1PadicLift hp hn j * Q - 1 ∈ Ideal.span {xn1PadicLift hp hn i} := by
    have h0 : Ideal.Quotient.mk (Ideal.span {xn1PadicLift hp hn i})
        (xn1PadicLift hp hn j * Q - 1) = 0 := by
      rw [map_sub, h1, map_one, sub_self]
    exact Ideal.Quotient.eq_zero_iff_mem.mp h0
  obtain ⟨R, hR⟩ := Ideal.mem_span_singleton.mp hmem
  refine ⟨-R, Q, ?_⟩
  have e : xn1PadicLift hp hn j * Q - 1 = xn1PadicLift hp hn i * R := hR
  linear_combination e

-- the Hensel lifts multiply to X^n - 1
theorem xn1PadicLift_prod {p n : ℕ} [Fact p.Prime] (hp : p.Prime) (hn : ¬ p ∣ n) :
    ∏ i : ↥(xn1Factors (p := p) (n := n)), xn1PadicLift hp hn i = X ^ n - 1 := by
  haveI : Fact p.Prime := ⟨hp⟩
  have h1 : 1 ≤ n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h
      exact absurd (dvd_zero p) hn
    · exact h
  have hdvd : (∏ i : ↥(xn1Factors (p := p) (n := n)), xn1PadicLift hp hn i) ∣
      X ^ n - 1 := by
    have key : ∀ s : Finset ↥(xn1Factors (p := p) (n := n)),
        (∏ i ∈ s, xn1PadicLift hp hn i) ∣ X ^ n - 1 := by
      intro s
      induction s using Finset.induction with
      | empty => simp
      | @insert b s hb ih =>
        rw [Finset.prod_insert hb]
        apply IsCoprime.mul_dvd _ (xn1PadicLift_dvd hp hn b) ih
        apply IsCoprime.prod_right
        intro i hi
        exact xn1PadicLift_coprime hp hn (fun heq => hb (heq ▸ hi))
    exact key Finset.univ
  have hdeg : (∏ i : ↥(xn1Factors (p := p) (n := n)),
      xn1PadicLift hp hn i).natDegree =
      (X ^ n - 1 : Polynomial (PadicInt p)).natDegree := by
    have hd1 : (∏ i : ↥(xn1Factors (p := p) (n := n)),
        xn1PadicLift hp hn i).natDegree =
        ∑ i : ↥(xn1Factors (p := p) (n := n)),
          (xn1PadicLift hp hn i).natDegree :=
      natDegree_finset_prod_of_monic (fun i _ => (xn1PadicLift_spec hp hn i).1)
    have hd2 : (∑ i : ↥(xn1Factors (p := p) (n := n)),
          (xn1PadicLift hp hn i).natDegree) =
        ∑ i : ↥(xn1Factors (p := p) (n := n)),
          (i : Polynomial (ZMod p)).natDegree := by
      apply Finset.sum_congr rfl
      intro i _
      exact (xn1PadicLift_spec hp hn i).2.2.2.2
    have hd3 : (∑ i : ↥(xn1Factors (p := p) (n := n)),
          (i : Polynomial (ZMod p)).natDegree) =
        (∏ f ∈ xn1Factors (p := p) (n := n), f).natDegree := by
      rw [natDegree_finset_prod_of_monic
        (fun f hf => ((mem_xn1Factors hp hn).mp hf).1)]
      exact Finset.sum_attach _ _
    have e1 : (X ^ n - 1 : Polynomial (ZMod p)).natDegree = n := by
      have h := natDegree_X_pow_sub_C (1 : ZMod p) (n := n)
      simpa using h
    have e2 : (X ^ n - 1 : Polynomial (PadicInt p)).natDegree = n := by
      have h := natDegree_X_pow_sub_C (1 : PadicInt p) (n := n)
      simpa using h
    rw [hd1, hd2, hd3, xn1Factors_prod hp hn, e1, e2]
  have hmon_prod : (∏ i : ↥(xn1Factors (p := p) (n := n)),
      xn1PadicLift hp hn i).Monic := by
    apply monic_finset_prod
    intro i _
    exact (xn1PadicLift_spec hp hn i).1
  have hmon_xn1 : (X ^ n - 1 : Polynomial (PadicInt p)).Monic := by
    have h := Polynomial.monic_X_pow_sub (p := (1 : Polynomial (PadicInt p))) (n := n)
      (by rw [degree_one]; exact_mod_cast h1)
    simpa using h
  exact (Polynomial.eq_of_monic_of_dvd_of_natDegree_le hmon_prod hmon_xn1 hdvd
    (le_of_eq hdeg.symm)).symm

-- CRT decomposition of the p-adic cyclic ring into the quotient rings
noncomputable def crtCycRinf {p n : ℕ} [Fact p.Prime] (hp : p.Prime) (hn : ¬ p ∣ n) :
    CycRinf p n ≃+* (∀ i : ↥(xn1Factors (p := p) (n := n)),
      Polynomial (PadicInt p) ⧸ Ideal.span {xn1PadicLift hp hn i}) :=
  crt_equiv_of_iInf (fun i => Ideal.span {xn1PadicLift hp hn i})
    (Ideal.span {X ^ n - 1}) (by
      intro i j hij
      exact isCoprime_span_singleton.mpr (xn1PadicLift_coprime hp hn hij))
    (by
      rw [iInf_span_singleton_eq_span_prod _ (by
        intro i j hij
        exact xn1PadicLift_coprime hp hn hij)]
      rw [xn1PadicLift_prod hp hn])

theorem crtCycRinf_mk {p n : ℕ} [Fact p.Prime] (hp : p.Prime) (hn : ¬ p ∣ n)
    (x : Polynomial (PadicInt p)) (i : ↥(xn1Factors (p := p) (n := n))) :
    crtCycRinf hp hn (Ideal.Quotient.mk (Ideal.span {X ^ n - 1}) x) i =
      Ideal.Quotient.mk (Ideal.span {xn1PadicLift hp hn i}) x :=
  crt_equiv_mk _ _ _ _ x i

-- the CRT map as a ring hom, so its codomain is fixed
noncomputable abbrev crtCycRinfHom {p n : ℕ} [Fact p.Prime] (hp : p.Prime) (hn : ¬ p ∣ n) :
    CycRinf p n →+* (∀ i : ↥(xn1Factors (p := p) (n := n)),
      Polynomial (PadicInt p) ⧸ Ideal.span {xn1PadicLift hp hn i}) :=
  crtCycRinf hp hn

theorem crtCycRinf_mk' {p n : ℕ} [Fact p.Prime] (hp : p.Prime) (hn : ¬ p ∣ n)
    (x : Polynomial (PadicInt p)) (i : ↥(xn1Factors (p := p) (n := n))) :
    ((crtCycRinfHom hp hn)
      (Ideal.Quotient.mk (Ideal.span {X ^ n - 1}) x)) i =
      Ideal.Quotient.mk (Ideal.span {xn1PadicLift hp hn i}) x :=
  crtCycRinf_mk hp hn x i

-- the class of a lifted factor is a unit in the other p-adic components
theorem isUnit_mk_of_coprime_padic {p n : ℕ} [Fact p.Prime] (hp : p.Prime) (hn : ¬ p ∣ n)
    {i j : ↥(xn1Factors (p := p) (n := n))} (hij : i ≠ j) :
    IsUnit (Ideal.Quotient.mk (Ideal.span {xn1PadicLift hp hn j})
      (xn1PadicLift hp hn i)) := by
  obtain ⟨u, v, huv⟩ := xn1PadicLift_coprime hp hn hij
  have h0 : Ideal.Quotient.mk (Ideal.span {xn1PadicLift hp hn j})
      (xn1PadicLift hp hn j) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  have h2 : Ideal.Quotient.mk (Ideal.span {xn1PadicLift hp hn j}) u *
      Ideal.Quotient.mk (Ideal.span {xn1PadicLift hp hn j})
        (xn1PadicLift hp hn i) = 1 := by
    have h1 := congrArg
      (Ideal.Quotient.mk (Ideal.span {xn1PadicLift hp hn j})) huv
    rw [map_add, map_mul, map_mul, h0, mul_zero, add_zero, map_one] at h1
    exact h1
  exact ⟨⟨Ideal.Quotient.mk _ (xn1PadicLift hp hn i),
    Ideal.Quotient.mk _ u, by rw [mul_comm]; exact h2, h2⟩, rfl⟩

-- the image of a principal ideal generated by a lifted factor
theorem map_span_mk_lift_padic {p n : ℕ} [Fact p.Prime] (hp : p.Prime) (hn : ¬ p ∣ n)
    (i₀ : ↥(xn1Factors (p := p) (n := n))) :
    (Ideal.span {Ideal.Quotient.mk (Ideal.span {X ^ n - 1}) (xn1PadicLift hp hn i₀)}).map (crtCycRinfHom hp hn) =
      Ideal.pi (fun i => if i = i₀ then ⊥ else ⊤) := by
  rw [Ideal.map_span, Set.image_singleton, span_singleton_pi]
  have hfun : (fun i => Ideal.span {(crtCycRinfHom hp hn
        (Ideal.Quotient.mk (Ideal.span {X ^ n - 1}) (xn1PadicLift hp hn i₀))) i}) =
      (fun i => if i = i₀ then (⊥ : Ideal (Polynomial (PadicInt p) ⧸ Ideal.span {xn1PadicLift hp hn i})) else ⊤) := by
    funext i
    by_cases hi : i = i₀
    · subst hi
      rw [if_pos rfl, crtCycRinf_mk', Ideal.span_singleton_eq_bot]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
    · rw [if_neg hi, crtCycRinf_mk', Ideal.span_singleton_eq_top]
      exact isUnit_mk_of_coprime_padic hp hn (Ne.symm hi)
  rw [hfun]

-- the image of a two-generator ideal
theorem map_span_pair_mk_lift_padic {p n : ℕ} [Fact p.Prime] (hp : p.Prime) (hn : ¬ p ∣ n)
    (i₀ : ↥(xn1Factors (p := p) (n := n))) (j : ℕ) :
    (Ideal.span {Ideal.Quotient.mk (Ideal.span {X ^ n - 1}) (xn1PadicLift hp hn i₀), Ideal.Quotient.mk (Ideal.span {X ^ n - 1}) (C ((p : PadicInt p) ^ j))}).map (crtCycRinfHom hp hn) =
      Ideal.pi (fun i => if i = i₀ then Ideal.span {(Ideal.Quotient.mk (Ideal.span {xn1PadicLift hp hn i}) (C (p : PadicInt p))) ^ j} else ⊤) := by
  rw [Ideal.map_span, Set.image_pair, span_pair_pi]
  have hfun : (fun i => Ideal.span {(crtCycRinfHom hp hn
        (Ideal.Quotient.mk (Ideal.span {X ^ n - 1}) (xn1PadicLift hp hn i₀))) i,
      (crtCycRinfHom hp hn
        (Ideal.Quotient.mk (Ideal.span {X ^ n - 1})
          (C ((p : PadicInt p) ^ j)))) i}) =
      (fun i => if i = i₀ then
        Ideal.span {(Ideal.Quotient.mk (Ideal.span {xn1PadicLift hp hn i})
          (C (p : PadicInt p))) ^ j} else ⊤) := by
    funext i
    by_cases hi : i = i₀
    · rw [hi]
      rw [if_pos rfl, crtCycRinf_mk', crtCycRinf_mk']
      have h0 : Ideal.Quotient.mk (Ideal.span {xn1PadicLift hp hn i₀})
          (xn1PadicLift hp hn i₀) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
      have hpow : Ideal.Quotient.mk (Ideal.span {xn1PadicLift hp hn i₀})
          (C ((p : PadicInt p) ^ j)) =
          (Ideal.Quotient.mk (Ideal.span {xn1PadicLift hp hn i₀})
            (C (p : PadicInt p))) ^ j := by
        rw [← map_pow]
        congr 1
        rw [map_pow]
      rw [h0, hpow, span_zero_pair]
    · rw [if_neg hi, crtCycRinf_mk', crtCycRinf_mk', Ideal.eq_top_iff_one]
      obtain ⟨u, hu⟩ := isUnit_mk_of_coprime_padic hp hn (Ne.symm hi)
      have h1 : (1 : Polynomial (PadicInt p) ⧸ Ideal.span {xn1PadicLift hp hn i}) =
          Ideal.Quotient.mk (Ideal.span {xn1PadicLift hp hn i})
            (xn1PadicLift hp hn i₀) * ↑u⁻¹ := by
        rw [← hu, ← Units.val_mul, mul_inv_cancel, Units.val_one]
      rw [h1]
      exact Ideal.mul_mem_right _ _
        (Ideal.subset_span (Set.mem_insert _ _))
  rw [hfun]

-- Part 6: prime and primary ideals of one p-adic quotient ring, and the
-- fact that every monic irreducible divisor of X^n - 1 is a Hensel lift.

-- a power of an element is a unit only if the element is one
theorem isUnit_of_pow_isUnit {R : Type*} [CommRing R] {x : R} {k : ℕ}
    (hk : 1 ≤ k) (h : IsUnit (x ^ k)) : IsUnit x := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, (Nat.sub_add_cancel hk).symm⟩
  obtain ⟨u, hu⟩ := h
  refine ⟨⟨x, x ^ k' * ↑u⁻¹, ?_, ?_⟩, rfl⟩
  · calc x * (x ^ k' * ↑u⁻¹) = (x * x ^ k') * ↑u⁻¹ := by ring
      _ = (x ^ (k' + 1)) * ↑u⁻¹ := by rw [pow_succ']
      _ = ↑u * ↑u⁻¹ := by rw [← hu]
      _ = 1 := Units.mul_inv u
  · calc (x ^ k' * ↑u⁻¹) * x = (x * x ^ k') * ↑u⁻¹ := by ring
      _ = (x ^ (k' + 1)) * ↑u⁻¹ := by rw [pow_succ']
      _ = ↑u * ↑u⁻¹ := by rw [← hu]
      _ = 1 := Units.mul_inv u

-- the class of p is nonzero in a p-adic quotient ring
theorem mk_C_p_ne_zero {p : ℕ} [Fact p.Prime] {π : Polynomial (PadicInt p)}
    (hπmon : π.Monic) (hπirr : Irreducible (π.map padicRed)) :
    Ideal.Quotient.mk (Ideal.span {π}) (C (p : PadicInt p)) ≠ 0 := by
  have hp : p.Prime := Fact.out
  intro h0
  have hdvd : π ∣ C (p : PadicInt p) :=
    Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h0)
  have hdeg : π.natDegree ≤ (C (p : PadicInt p)).natDegree :=
    Polynomial.natDegree_le_of_dvd hdvd
      (C_ne_zero.mpr (by exact_mod_cast hp.ne_zero))
  rw [Polynomial.natDegree_C] at hdeg
  have hpos : 0 < π.natDegree := by
    have hπ : Irreducible π :=
      Polynomial.Monic.irreducible_of_irreducible_map padicRed π hπmon hπirr
    exact Polynomial.Monic.natDegree_pos_of_not_isUnit hπmon hπ.not_isUnit
  omega

-- a prime ideal of a p-adic quotient ring is (0) or (p)
theorem eq_span_mk_C_p_or_bot_of_isPrime {p : ℕ} [Fact p.Prime]
    {π : Polynomial (PadicInt p)} (hπmon : π.Monic)
    (hπirr : Irreducible (π.map padicRed))
    {J : Ideal (Polynomial (PadicInt p) ⧸ Ideal.span {π})} (hJ : J.IsPrime) :
    J = ⊥ ∨ J = Ideal.span {Ideal.Quotient.mk (Ideal.span {π}) (C (p : PadicInt p))} := by
  have hp : p.Prime := Fact.out
  have hπ : Irreducible π :=
    Polynomial.Monic.irreducible_of_irreducible_map padicRed π hπmon hπirr
  haveI : IsDomain (Polynomial (PadicInt p) ⧸ Ideal.span {π}) :=
    padic_quotient_isDomain hπ
  have hmcp0 : Ideal.Quotient.mk (Ideal.span {π}) (C (p : PadicInt p)) ≠ 0 :=
    mk_C_p_ne_zero hπmon hπirr
  rcases eq_span_pow_or_bot_of_ideal hπmon hπirr J with hbot | ⟨j, hj⟩
  · exact Or.inl hbot
  · rcases j with _ | j'
    · exfalso
      apply hJ.ne_top
      rw [hj, pow_zero]
      exact Ideal.span_singleton_eq_top.mpr isUnit_one
    · right
      have hj' : j' = 0 := by
        by_contra hj'ne
        have hj'pos : 1 ≤ j' := Nat.one_le_iff_ne_zero.mpr hj'ne
        have hmem : Ideal.Quotient.mk (Ideal.span {π}) (C (p : PadicInt p)) *
            (Ideal.Quotient.mk (Ideal.span {π}) (C (p : PadicInt p))) ^ j' ∈ J := by
          have e : Ideal.Quotient.mk (Ideal.span {π}) (C (p : PadicInt p)) *
              (Ideal.Quotient.mk (Ideal.span {π}) (C (p : PadicInt p))) ^ j' =
              (Ideal.Quotient.mk (Ideal.span {π}) (C (p : PadicInt p))) ^ (j' + 1) :=
            (pow_succ' _ _).symm
          rw [e, hj]
          exact Ideal.mem_span_singleton_self _
        rcases hJ.mem_or_mem hmem with h1 | h1
        · rw [hj] at h1
          obtain ⟨t, ht⟩ := Ideal.mem_span_singleton.mp h1
          have hcan : (1 : Polynomial (PadicInt p) ⧸ Ideal.span {π}) =
              (Ideal.Quotient.mk (Ideal.span {π}) (C (p : PadicInt p))) ^ j' * t := by
            have e1 : Ideal.Quotient.mk (Ideal.span {π}) (C (p : PadicInt p)) =
                Ideal.Quotient.mk (Ideal.span {π}) (C (p : PadicInt p)) *
                  ((Ideal.Quotient.mk (Ideal.span {π}) (C (p : PadicInt p))) ^ j' * t) := by
              calc Ideal.Quotient.mk (Ideal.span {π}) (C (p : PadicInt p))
                  = (Ideal.Quotient.mk (Ideal.span {π}) (C (p : PadicInt p))) ^ (j' + 1) * t := ht
                _ = (Ideal.Quotient.mk (Ideal.span {π}) (C (p : PadicInt p)) *
                    (Ideal.Quotient.mk (Ideal.span {π}) (C (p : PadicInt p))) ^ j') * t := by
                      rw [pow_succ']
                _ = Ideal.Quotient.mk (Ideal.span {π}) (C (p : PadicInt p)) *
                    ((Ideal.Quotient.mk (Ideal.span {π}) (C (p : PadicInt p))) ^ j' * t) := by
                      ring
            have e2 : Ideal.Quotient.mk (Ideal.span {π}) (C (p : PadicInt p)) * (1 : _) =
                Ideal.Quotient.mk (Ideal.span {π}) (C (p : PadicInt p)) *
                  ((Ideal.Quotient.mk (Ideal.span {π}) (C (p : PadicInt p))) ^ j' * t) := by
              rw [mul_one]
              exact e1
            exact mul_left_cancel₀ hmcp0 e2
          have hu : IsUnit ((Ideal.Quotient.mk (Ideal.span {π}) (C (p : PadicInt p))) ^ j') :=
            ⟨⟨(Ideal.Quotient.mk (Ideal.span {π}) (C (p : PadicInt p))) ^ j', t,
              hcan.symm, by rw [mul_comm]; exact hcan.symm⟩, rfl⟩
          have humcp : IsUnit (Ideal.Quotient.mk (Ideal.span {π}) (C (p : PadicInt p))) :=
            isUnit_of_pow_isUnit hj'pos hu
          have hred := red_ne_zero_of_isUnit hπmon hπirr _ humcp
          have h0 : redQuot (Ideal.Quotient.mk (Ideal.span {π}) (C (p : PadicInt p))) = 0 := by
            rw [redQuot_mk, Polynomial.map_C, padicRed_natCast_p, map_zero, map_zero]
          exact hred h0
        · rw [hj] at h1
          obtain ⟨t, ht⟩ := Ideal.mem_span_singleton.mp h1
          have hne : (Ideal.Quotient.mk (Ideal.span {π}) (C (p : PadicInt p))) ^ j' ≠ 0 :=
            pow_ne_zero j' hmcp0
          have hcan : (1 : Polynomial (PadicInt p) ⧸ Ideal.span {π}) =
              Ideal.Quotient.mk (Ideal.span {π}) (C (p : PadicInt p)) * t := by
            have e1 : (Ideal.Quotient.mk (Ideal.span {π}) (C (p : PadicInt p))) ^ j' =
                (Ideal.Quotient.mk (Ideal.span {π}) (C (p : PadicInt p))) ^ j' *
                  (Ideal.Quotient.mk (Ideal.span {π}) (C (p : PadicInt p)) * t) := by
              calc (Ideal.Quotient.mk (Ideal.span {π}) (C (p : PadicInt p))) ^ j'
                  = (Ideal.Quotient.mk (Ideal.span {π}) (C (p : PadicInt p))) ^ (j' + 1) * t := ht
                _ = (Ideal.Quotient.mk (Ideal.span {π}) (C (p : PadicInt p)) *
                    (Ideal.Quotient.mk (Ideal.span {π}) (C (p : PadicInt p))) ^ j') * t := by
                      rw [pow_succ']
                _ = (Ideal.Quotient.mk (Ideal.span {π}) (C (p : PadicInt p))) ^ j' *
                    (Ideal.Quotient.mk (Ideal.span {π}) (C (p : PadicInt p)) * t) := by
                      ring
            have e2 : (Ideal.Quotient.mk (Ideal.span {π}) (C (p : PadicInt p))) ^ j' * (1 : _) =
                (Ideal.Quotient.mk (Ideal.span {π}) (C (p : PadicInt p))) ^ j' *
                  (Ideal.Quotient.mk (Ideal.span {π}) (C (p : PadicInt p)) * t) := by
              rw [mul_one]
              exact e1
            exact mul_left_cancel₀ hne e2
          have humcp : IsUnit (Ideal.Quotient.mk (Ideal.span {π}) (C (p : PadicInt p))) :=
            ⟨⟨Ideal.Quotient.mk (Ideal.span {π}) (C (p : PadicInt p)), t,
              hcan.symm, by rw [mul_comm]; exact hcan.symm⟩, rfl⟩
          have hred := red_ne_zero_of_isUnit hπmon hπirr _ humcp
          have h0 : redQuot (Ideal.Quotient.mk (Ideal.span {π}) (C (p : PadicInt p))) = 0 := by
            rw [redQuot_mk, Polynomial.map_C, padicRed_natCast_p, map_zero, map_zero]
          exact hred h0
      rw [hj'] at hj
      rw [hj, zero_add, pow_one]

-- the ideal (p) of a p-adic quotient ring is prime
theorem isPrime_span_mk_C_p_padic {p : ℕ} [Fact p.Prime] {π : Polynomial (PadicInt p)}
    (hπmon : π.Monic) (hπirr : Irreducible (π.map padicRed)) :
    (Ideal.span {Ideal.Quotient.mk (Ideal.span {π}) (C (p : PadicInt p))}).IsPrime :=
  (isMaximal_span_mk_C_p hπmon hπirr).isPrime

-- the zero ideal of a p-adic quotient ring is primary
theorem isPrimary_bot_padic {p : ℕ} [Fact p.Prime] {π : Polynomial (PadicInt p)}
    (hπ : Irreducible π) :
    (⊥ : Ideal (Polynomial (PadicInt p) ⧸ Ideal.span {π})).IsPrimary := by
  haveI : IsDomain (Polynomial (PadicInt p) ⧸ Ideal.span {π}) :=
    padic_quotient_isDomain hπ
  rw [Ideal.isPrimary_iff]
  refine ⟨?_, ?_⟩
  · intro htop
    have h1 : (1 : Polynomial (PadicInt p) ⧸ Ideal.span {π}) ∈
        (⊥ : Ideal (Polynomial (PadicInt p) ⧸ Ideal.span {π})) := by
      rw [htop]
      exact Submodule.mem_top
    exact one_ne_zero (Ideal.mem_bot.mp h1)
  · intro x y hxy
    rw [Ideal.mem_bot] at hxy
    rcases eq_zero_or_eq_zero_of_mul_eq_zero hxy with hx | hy
    · exact Or.inl (Ideal.mem_bot.mpr hx)
    · right
      apply Ideal.mem_radical_iff.mpr
      exact ⟨1, by rw [pow_one]; exact Ideal.mem_bot.mpr hy⟩

-- powers of (p) in a p-adic quotient ring are primary
theorem isPrimary_span_pow_padic {p : ℕ} [Fact p.Prime] {π : Polynomial (PadicInt p)}
    (hπmon : π.Monic) (hπirr : Irreducible (π.map padicRed)) {i : ℕ} (hi : 1 ≤ i) :
    (Ideal.span {(Ideal.Quotient.mk (Ideal.span {π}) (C (p : PadicInt p))) ^ i}).IsPrimary := by
  have hπ : Irreducible π :=
    Polynomial.Monic.irreducible_of_irreducible_map padicRed π hπmon hπirr
  haveI : IsDomain (Polynomial (PadicInt p) ⧸ Ideal.span {π}) :=
    padic_quotient_isDomain hπ
  rw [Ideal.isPrimary_iff]
  refine ⟨?_, ?_⟩
  · intro htop
    have hunit : IsUnit ((Ideal.Quotient.mk (Ideal.span {π}) (C (p : PadicInt p))) ^ i) :=
      Ideal.span_singleton_eq_top.mp htop
    have humcp : IsUnit (Ideal.Quotient.mk (Ideal.span {π}) (C (p : PadicInt p))) :=
      isUnit_of_pow_isUnit hi hunit
    have hred := red_ne_zero_of_isUnit hπmon hπirr _ humcp
    have h0 : redQuot (Ideal.Quotient.mk (Ideal.span {π}) (C (p : PadicInt p))) = 0 := by
      rw [redQuot_mk, Polynomial.map_C, padicRed_natCast_p, map_zero, map_zero]
    exact hred h0
  · intro x y hxy
    by_cases hy : y ∈ Ideal.span {Ideal.Quotient.mk (Ideal.span {π}) (C (p : PadicInt p))}
    · right
      apply Ideal.mem_radical_iff.mpr
      refine ⟨i, ?_⟩
      obtain ⟨z, hz⟩ := Ideal.mem_span_singleton.mp hy
      rw [hz, mul_pow]
      exact Ideal.mem_span_singleton.mpr ⟨z ^ i, rfl⟩
    · left
      have hunit : IsUnit y := by
        by_contra hnot
        exact hy (mem_span_mk_C_p_of_not_isUnit hπmon hπirr hnot)
      obtain ⟨u, hu⟩ := hunit
      have hx : x = (x * (↑u : Polynomial (PadicInt p) ⧸ Ideal.span {π})) *
          (↑u⁻¹ : Polynomial (PadicInt p) ⧸ Ideal.span {π}) := by
        rw [mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]
      rw [hx]
      have hxy' : x * (↑u : Polynomial (PadicInt p) ⧸ Ideal.span {π}) ∈
          Ideal.span {(Ideal.Quotient.mk (Ideal.span {π}) (C (p : PadicInt p))) ^ i} := by
        rw [← hu] at hxy
        exact hxy
      exact (Ideal.span {(Ideal.Quotient.mk (Ideal.span {π}) (C (p : PadicInt p))) ^ i}).mul_mem_right _ hxy'

-- every monic irreducible divisor of X^n - 1 over PadicInt p is a Hensel lift
theorem eq_xn1PadicLift_of_monic_irreducible_dvd {p n : ℕ} [Fact p.Prime] (hp : p.Prime)
    (hn : ¬ p ∣ n) {π : Polynomial (PadicInt p)} (hπmon : π.Monic)
    (hπirr : Irreducible π) (hπdvd : π ∣ X ^ n - 1) :
    ∃ i : ↥(xn1Factors (p := p) (n := n)), π = xn1PadicLift hp hn i := by
  haveI : Fact p.Prime := ⟨hp⟩
  obtain ⟨Q, hQ⟩ := hπdvd
  have hπbarmon : (π.map padicRed).Monic := hπmon.map padicRed
  have hπbarne : π.map padicRed ≠ 0 := hπbarmon.ne_zero
  have hπbarnunit : ¬ IsUnit (π.map padicRed) := by
    intro hu
    obtain ⟨r, -, hcr⟩ := Polynomial.isUnit_iff.mp hu
    have hdeg : (π.map padicRed).natDegree = 0 := by
      rw [← hcr]
      exact Polynomial.natDegree_C r
    have hpos : 0 < (π.map padicRed).natDegree := by
      rw [hπmon.natDegree_map padicRed]
      exact Polynomial.Monic.natDegree_pos_of_not_isUnit hπmon hπirr.not_isUnit
    omega
  have hπbardvd : π.map padicRed ∣ X ^ n - 1 := by
    have h := congrArg (Polynomial.map padicRed) hQ
    rw [Polynomial.map_mul] at h
    have hmap : (X ^ n - 1 : Polynomial (PadicInt p)).map padicRed = X ^ n - 1 := by simp
    rw [hmap] at h
    exact ⟨Q.map padicRed, h⟩
  obtain ⟨g, hgirr, hgdvd⟩ := WfDvdMonoid.exists_irreducible_factor hπbarnunit hπbarne
  have hnorm_dvd : normalize g ∣ π.map padicRed := by
    obtain ⟨u, hu⟩ := (associated_normalize g).symm
    exact dvd_trans ⟨↑u, hu.symm⟩ hgdvd
  have hmem : normalize g ∈ xn1Factors (p := p) (n := n) := by
    rw [mem_xn1Factors hp hn]
    exact ⟨Polynomial.monic_normalize hgirr.ne_zero,
      (associated_normalize g).irreducible hgirr,
      dvd_trans hnorm_dvd hπbardvd⟩
  refine ⟨⟨normalize g, hmem⟩, ?_⟩
  set G := xn1PadicLift hp hn ⟨normalize g, hmem⟩ with hGdef
  have hGmon : G.Monic := (xn1PadicLift_spec hp hn ⟨normalize g, hmem⟩).1
  have hGirr : Irreducible G := (xn1PadicLift_spec hp hn ⟨normalize g, hmem⟩).2.2.2.1
  have hGred : G.map padicRed = normalize g :=
    (xn1PadicLift_spec hp hn ⟨normalize g, hmem⟩).2.1
  have hGdvd : G ∣ X ^ n - 1 := xn1PadicLift_dvd hp hn ⟨normalize g, hmem⟩
  haveI : IsDomain (Polynomial (PadicInt p) ⧸ Ideal.span {G}) :=
    padic_quotient_isDomain hGirr
  have h0 : Ideal.Quotient.mk (Ideal.span {G}) (π * Q) = 0 := by
    rw [hQ.symm]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr hGdvd)
  have hmul : Ideal.Quotient.mk (Ideal.span {G}) π * Ideal.Quotient.mk (Ideal.span {G}) Q = 0 := by
    rw [← map_mul]
    exact h0
  rcases eq_zero_or_eq_zero_of_mul_eq_zero hmul with hπ0 | hQ0
  · have hdvd : G ∣ π :=
      Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hπ0)
    have hassoc := Irreducible.associated_of_dvd hGirr hπirr hdvd
    exact (Polynomial.eq_of_monic_of_associated hGmon hπmon hassoc).symm
  · have hdvdQ : G ∣ Q :=
      Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hQ0)
    have hbarQ : G.map padicRed ∣ Q.map padicRed := by
      obtain ⟨R, hR⟩ := hdvdQ
      exact ⟨R.map padicRed, by rw [← Polynomial.map_mul, ← hR]⟩
    rw [hGred] at hbarQ
    have hprod : π.map padicRed * Q.map padicRed = X ^ n - 1 := by
      have h := congrArg (Polynomial.map padicRed) hQ.symm
      rw [Polynomial.map_mul] at h
      have hmap : (X ^ n - 1 : Polynomial (PadicInt p)).map padicRed = X ^ n - 1 := by simp
      rw [hmap] at h
      exact h
    have hsq2 : normalize g * normalize g ∣ X ^ n - 1 := by
      rw [← hprod]
      exact mul_dvd_mul hnorm_dvd hbarQ
    have hsq : Squarefree (X ^ n - 1 : Polynomial (ZMod p)) := (xn1_separable hn).squarefree
    have hu : IsUnit (normalize g) := hsq _ hsq2
    exact absurd hu ((associated_normalize g).irreducible hgirr).not_isUnit

-- Part 7: the p-adic claim parts and the three full claims, new in W168.
-- The claim defs live in the repo file Audit A5816 (imported above); the three
-- prove_claim theorems below are typed against Audit.A5816.claim_1/2/3.




-- claim_1, p-adic part: prime ideals of the p-adic cyclic ring
theorem claim_1_inf : ∀ (p n : ℕ) [Fact p.Prime], 0 < n → ¬ p ∣ n →
    ∀ I : Ideal (CycRinf p n),
      (I = ⊥ ∨ I = ⊤ ∨ I.IsPrime) ↔
        I = ⊥ ∨ I = ⊤ ∨
          (∃ π : Polynomial (PadicInt p),
            π.Monic ∧ Irreducible π ∧ π ∣ X ^ n - 1 ∧
              I = Ideal.span {Ideal.Quotient.mk _ π}) ∨
          ∃ π : Polynomial (PadicInt p),
            π.Monic ∧ Irreducible π ∧ π ∣ X ^ n - 1 ∧
              I = Ideal.span {Ideal.Quotient.mk _ π, Ideal.Quotient.mk _ (C (p : PadicInt p))} := by
  intro p n _ hn0 hn I
  have hp : p.Prime := Fact.out
  constructor
  · rintro (rfl | rfl | hI)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · right; right
      have hmap : (I.map (crtCycRinfHom hp hn)).IsPrime :=
        (isPrime_map_equiv (crtCycRinf hp hn)).mpr hI
      rw [pi_ideal_eq (P := I.map (crtCycRinfHom hp hn))] at hmap
      rw [isPrime_pi_iff] at hmap
      obtain ⟨i₀, hi₀prime, hi₀top⟩ := hmap
      have hirr : Irreducible ((xn1PadicLift hp hn i₀).map padicRed) := by
        rw [(xn1PadicLift_spec hp hn i₀).2.1]
        exact ((mem_xn1Factors hp hn).mp i₀.2).2.1
      rcases eq_span_mk_C_p_or_bot_of_isPrime (xn1PadicLift_spec hp hn i₀).1
          hirr hi₀prime with hbot | hmax
      · left
        refine ⟨xn1PadicLift hp hn i₀, (xn1PadicLift_spec hp hn i₀).1,
          (xn1PadicLift_spec hp hn i₀).2.2.2.1, (xn1PadicLift_dvd hp hn i₀), ?_⟩
        have hKJ : (fun i => if i = i₀ then (⊥ : Ideal (Polynomial (PadicInt p) ⧸ Ideal.span {xn1PadicLift hp hn i})) else ⊤) =
            (fun i => (I.map (crtCycRinfHom hp hn)).map (Pi.evalRingHom _ i)) := by
          funext i
          by_cases hi : i = i₀
          · subst hi
            rw [if_pos rfl]
            exact hbot.symm
          · rw [if_neg hi]
            exact (hi₀top i hi).symm
        have hmapS : (Ideal.span {Ideal.Quotient.mk (Ideal.span {X ^ n - 1}) (xn1PadicLift hp hn i₀)}).map (crtCycRinfHom hp hn) = I.map (crtCycRinfHom hp hn) := by
          rw [map_span_mk_lift_padic hp hn i₀,
            pi_ideal_eq (P := I.map (crtCycRinfHom hp hn)), hKJ]
        have h1 := congrArg (Ideal.comap (crtCycRinfHom hp hn)) hmapS
        rw [comap_map_equiv, comap_map_equiv] at h1
        exact h1.symm
      · right
        refine ⟨xn1PadicLift hp hn i₀, (xn1PadicLift_spec hp hn i₀).1,
          (xn1PadicLift_spec hp hn i₀).2.2.2.1, (xn1PadicLift_dvd hp hn i₀), ?_⟩
        rw [show (C (p : PadicInt p)) = C ((p : PadicInt p) ^ 1) by rw [pow_one]]
        have hKJ : (fun i => if i = i₀ then
              Ideal.span {(Ideal.Quotient.mk (Ideal.span {xn1PadicLift hp hn i})
                (C (p : PadicInt p))) ^ 1} else ⊤) =
              (fun i => (I.map (crtCycRinfHom hp hn)).map (Pi.evalRingHom _ i)) := by
          funext i
          by_cases hi : i = i₀
          · subst hi
            rw [if_pos rfl, pow_one]
            exact hmax.symm
          · rw [if_neg hi]
            exact (hi₀top i hi).symm
        have hmapS : (Ideal.span {Ideal.Quotient.mk (Ideal.span {X ^ n - 1}) (xn1PadicLift hp hn i₀), Ideal.Quotient.mk (Ideal.span {X ^ n - 1}) (C ((p : PadicInt p) ^ 1))}).map (crtCycRinfHom hp hn) = I.map (crtCycRinfHom hp hn) := by
          rw [map_span_pair_mk_lift_padic hp hn i₀ 1,
            pi_ideal_eq (P := I.map (crtCycRinfHom hp hn)), hKJ]
        have h1 := congrArg (Ideal.comap (crtCycRinfHom hp hn)) hmapS
        rw [comap_map_equiv, comap_map_equiv] at h1
        exact h1.symm
  · rintro (rfl | rfl | ⟨π, hπmon, hπirr, hπdvd, rfl⟩ | ⟨π, hπmon, hπirr, hπdvd, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · right; right
      obtain ⟨i₀, hπeq⟩ := eq_xn1PadicLift_of_monic_irreducible_dvd hp hn hπmon hπirr hπdvd
      have hmap : (Ideal.span {Ideal.Quotient.mk (Ideal.span {X ^ n - 1}) π}).map (crtCycRinfHom hp hn) =
          Ideal.pi (fun i => if i = i₀ then (⊥ : Ideal (Polynomial (PadicInt p) ⧸ Ideal.span {xn1PadicLift hp hn i})) else ⊤) := by
        rw [hπeq, map_span_mk_lift_padic hp hn i₀]
      have hprim : (Ideal.pi (fun i => if i = i₀ then (⊥ : Ideal (Polynomial (PadicInt p) ⧸ Ideal.span {xn1PadicLift hp hn i})) else ⊤)).IsPrime := by
        rw [isPrime_pi_iff]
        refine ⟨i₀, ?_, ?_⟩
        · rw [if_pos rfl]
          exact padic_quotient_bot_isPrime (xn1PadicLift_spec hp hn i₀).2.2.2.1
        · intro j hj
          rw [if_neg hj]
      have hmapprim : ((Ideal.span {Ideal.Quotient.mk (Ideal.span {X ^ n - 1}) π}).map (crtCycRinfHom hp hn)).IsPrime := by
        rw [hmap]
        exact hprim
      exact (isPrime_map_equiv (crtCycRinf hp hn)).mp hmapprim
    · right; right
      obtain ⟨i₀, hπeq⟩ := eq_xn1PadicLift_of_monic_irreducible_dvd hp hn hπmon hπirr hπdvd
      have hmap : (Ideal.span {Ideal.Quotient.mk (Ideal.span {X ^ n - 1}) π, Ideal.Quotient.mk (Ideal.span {X ^ n - 1}) (C (p : PadicInt p))}).map (crtCycRinfHom hp hn) =
          Ideal.pi (fun i => if i = i₀ then Ideal.span {(Ideal.Quotient.mk (Ideal.span {xn1PadicLift hp hn i}) (C (p : PadicInt p))) ^ 1} else ⊤) := by
        rw [hπeq]
        conv_lhs => rw [show (C (p : PadicInt p)) = C ((p : PadicInt p) ^ 1) by
          rw [pow_one]]
        rw [map_span_pair_mk_lift_padic hp hn i₀ 1]
      have hprim : (Ideal.pi (fun i => if i = i₀ then Ideal.span {(Ideal.Quotient.mk (Ideal.span {xn1PadicLift hp hn i}) (C (p : PadicInt p))) ^ 1} else ⊤)).IsPrime := by
        rw [isPrime_pi_iff]
        refine ⟨i₀, ?_, ?_⟩
        · rw [if_pos rfl, pow_one]
          exact isPrime_span_mk_C_p_padic (xn1PadicLift_spec hp hn i₀).1 (by
            rw [(xn1PadicLift_spec hp hn i₀).2.1]
            exact ((mem_xn1Factors hp hn).mp i₀.2).2.1)
        · intro j hj
          rw [if_neg hj]
      have hmapprim : ((Ideal.span {Ideal.Quotient.mk (Ideal.span {X ^ n - 1}) π, Ideal.Quotient.mk (Ideal.span {X ^ n - 1}) (C (p : PadicInt p))}).map (crtCycRinfHom hp hn)).IsPrime := by
        rw [hmap]
        exact hprim
      exact (isPrime_map_equiv (crtCycRinf hp hn)).mp hmapprim

-- claim_2, p-adic part: primary ideals of the p-adic cyclic ring
theorem claim_2_inf : ∀ (p n : ℕ) [Fact p.Prime], 0 < n → ¬ p ∣ n →
    ∀ I : Ideal (CycRinf p n),
      (I = ⊥ ∨ I = ⊤ ∨ I.IsPrimary) ↔
        I = ⊥ ∨ I = ⊤ ∨
          (∃ π : Polynomial (PadicInt p),
            π.Monic ∧ Irreducible π ∧ π ∣ X ^ n - 1 ∧
              I = Ideal.span {Ideal.Quotient.mk _ π}) ∨
          ∃ (π : Polynomial (PadicInt p)) (i : ℕ),
            π.Monic ∧ Irreducible π ∧ π ∣ X ^ n - 1 ∧ 1 ≤ i ∧
              I = Ideal.span {Ideal.Quotient.mk _ π, Ideal.Quotient.mk _ (C ((p : PadicInt p) ^ i))} := by
  intro p n _ hn0 hn I
  have hp : p.Prime := Fact.out
  constructor
  · rintro (rfl | rfl | hI)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · right; right
      have hmap : (I.map (crtCycRinfHom hp hn)).IsPrimary :=
        (isPrimary_map_equiv (crtCycRinf hp hn)).mpr hI
      rw [pi_ideal_eq (P := I.map (crtCycRinfHom hp hn))] at hmap
      rw [isPrimary_pi_iff] at hmap
      obtain ⟨i₀, hi₀prim, hi₀top⟩ := hmap
      have hirr : Irreducible ((xn1PadicLift hp hn i₀).map padicRed) := by
        rw [(xn1PadicLift_spec hp hn i₀).2.1]
        exact ((mem_xn1Factors hp hn).mp i₀.2).2.1
      rcases eq_span_pow_or_bot_of_ideal (xn1PadicLift_spec hp hn i₀).1 hirr
          ((I.map (crtCycRinfHom hp hn)).map (Pi.evalRingHom _ i₀)) with hbot | ⟨j, hj⟩
      · left
        refine ⟨xn1PadicLift hp hn i₀, (xn1PadicLift_spec hp hn i₀).1,
          (xn1PadicLift_spec hp hn i₀).2.2.2.1, (xn1PadicLift_dvd hp hn i₀), ?_⟩
        have hKJ : (fun i => if i = i₀ then (⊥ : Ideal (Polynomial (PadicInt p) ⧸ Ideal.span {xn1PadicLift hp hn i})) else ⊤) =
            (fun i => (I.map (crtCycRinfHom hp hn)).map (Pi.evalRingHom _ i)) := by
          funext i
          by_cases hi : i = i₀
          · subst hi
            rw [if_pos rfl]
            exact hbot.symm
          · rw [if_neg hi]
            exact (hi₀top i hi).symm
        have hmapS : (Ideal.span {Ideal.Quotient.mk (Ideal.span {X ^ n - 1}) (xn1PadicLift hp hn i₀)}).map (crtCycRinfHom hp hn) = I.map (crtCycRinfHom hp hn) := by
          rw [map_span_mk_lift_padic hp hn i₀,
            pi_ideal_eq (P := I.map (crtCycRinfHom hp hn)), hKJ]
        have h1 := congrArg (Ideal.comap (crtCycRinfHom hp hn)) hmapS
        rw [comap_map_equiv, comap_map_equiv] at h1
        exact h1.symm
      · rcases Nat.eq_zero_or_pos j with hj0 | hjpos
        · exfalso
          have htop : (I.map (crtCycRinfHom hp hn)).map (Pi.evalRingHom _ i₀) = ⊤ := by
            rw [hj, hj0, pow_zero]
            exact Ideal.span_singleton_eq_top.mpr isUnit_one
          exact (Ideal.isPrimary_iff.mp hi₀prim).1 htop
        · right
          refine ⟨xn1PadicLift hp hn i₀, j, (xn1PadicLift_spec hp hn i₀).1,
            (xn1PadicLift_spec hp hn i₀).2.2.2.1, (xn1PadicLift_dvd hp hn i₀),
            hjpos, ?_⟩
          have hKJ : (fun i => if i = i₀ then
                Ideal.span {(Ideal.Quotient.mk (Ideal.span {xn1PadicLift hp hn i})
                  (C (p : PadicInt p))) ^ j} else ⊤) =
                (fun i => (I.map (crtCycRinfHom hp hn)).map (Pi.evalRingHom _ i)) := by
            funext i
            by_cases hi : i = i₀
            · subst hi
              rw [if_pos rfl]
              exact hj.symm
            · rw [if_neg hi]
              exact (hi₀top i hi).symm
          have hmapS : (Ideal.span {Ideal.Quotient.mk (Ideal.span {X ^ n - 1}) (xn1PadicLift hp hn i₀), Ideal.Quotient.mk (Ideal.span {X ^ n - 1}) (C ((p : PadicInt p) ^ j))}).map (crtCycRinfHom hp hn) = I.map (crtCycRinfHom hp hn) := by
            rw [map_span_pair_mk_lift_padic hp hn i₀ j,
              pi_ideal_eq (P := I.map (crtCycRinfHom hp hn)), hKJ]
          have h1 := congrArg (Ideal.comap (crtCycRinfHom hp hn)) hmapS
          rw [comap_map_equiv, comap_map_equiv] at h1
          exact h1.symm
  · rintro (rfl | rfl | ⟨π, hπmon, hπirr, hπdvd, rfl⟩ | ⟨π, i, hπmon, hπirr, hπdvd, hi1, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · right; right
      obtain ⟨i₀, hπeq⟩ := eq_xn1PadicLift_of_monic_irreducible_dvd hp hn hπmon hπirr hπdvd
      have hmap : (Ideal.span {Ideal.Quotient.mk (Ideal.span {X ^ n - 1}) π}).map (crtCycRinfHom hp hn) =
          Ideal.pi (fun i => if i = i₀ then (⊥ : Ideal (Polynomial (PadicInt p) ⧸ Ideal.span {xn1PadicLift hp hn i})) else ⊤) := by
        rw [hπeq, map_span_mk_lift_padic hp hn i₀]
      have hprim : (Ideal.pi (fun i => if i = i₀ then (⊥ : Ideal (Polynomial (PadicInt p) ⧸ Ideal.span {xn1PadicLift hp hn i})) else ⊤)).IsPrimary := by
        rw [isPrimary_pi_iff]
        refine ⟨i₀, ?_, ?_⟩
        · rw [if_pos rfl]
          exact isPrimary_bot_padic (xn1PadicLift_spec hp hn i₀).2.2.2.1
        · intro j hj
          rw [if_neg hj]
      have hmapprim : ((Ideal.span {Ideal.Quotient.mk (Ideal.span {X ^ n - 1}) π}).map (crtCycRinfHom hp hn)).IsPrimary := by
        rw [hmap]
        exact hprim
      exact (isPrimary_map_equiv (crtCycRinf hp hn)).mp hmapprim
    · right; right
      obtain ⟨i₀, hπeq⟩ := eq_xn1PadicLift_of_monic_irreducible_dvd hp hn hπmon hπirr hπdvd
      have hmap : (Ideal.span {Ideal.Quotient.mk (Ideal.span {X ^ n - 1}) π, Ideal.Quotient.mk (Ideal.span {X ^ n - 1}) (C ((p : PadicInt p) ^ i))}).map (crtCycRinfHom hp hn) =
          Ideal.pi (fun k => if k = i₀ then Ideal.span {(Ideal.Quotient.mk (Ideal.span {xn1PadicLift hp hn k}) (C (p : PadicInt p))) ^ i} else ⊤) := by
        rw [hπeq, map_span_pair_mk_lift_padic hp hn i₀ i]
      have hprim : (Ideal.pi (fun k => if k = i₀ then Ideal.span {(Ideal.Quotient.mk (Ideal.span {xn1PadicLift hp hn k}) (C (p : PadicInt p))) ^ i} else ⊤)).IsPrimary := by
        rw [isPrimary_pi_iff]
        refine ⟨i₀, ?_, ?_⟩
        · rw [if_pos rfl]
          exact isPrimary_span_pow_padic (xn1PadicLift_spec hp hn i₀).1 (by
            rw [(xn1PadicLift_spec hp hn i₀).2.1]
            exact ((mem_xn1Factors hp hn).mp i₀.2).2.1) hi1
        · intro j hj
          rw [if_neg hj]
      have hmapprim : ((Ideal.span {Ideal.Quotient.mk (Ideal.span {X ^ n - 1}) π, Ideal.Quotient.mk (Ideal.span {X ^ n - 1}) (C ((p : PadicInt p) ^ i))}).map (crtCycRinfHom hp hn)).IsPrimary := by
        rw [hmap]
        exact hprim
      exact (isPrimary_map_equiv (crtCycRinf hp hn)).mp hmapprim

-- claim_3, p-adic part: prime ideals with trivial ideals excluded
theorem claim_3_inf : ∀ (p n : ℕ) [Fact p.Prime], 0 < n → ¬ p ∣ n →
    ∀ I : Ideal (CycRinf p n), I ≠ ⊥ → I ≠ ⊤ →
      (I.IsPrime ↔
        (∃ π : Polynomial (PadicInt p),
          π.Monic ∧ Irreducible π ∧ π ∣ X ^ n - 1 ∧
            I = Ideal.span {Ideal.Quotient.mk _ π}) ∨
        ∃ π : Polynomial (PadicInt p),
          π.Monic ∧ Irreducible π ∧ π ∣ X ^ n - 1 ∧
            I = Ideal.span {Ideal.Quotient.mk _ π, Ideal.Quotient.mk _ (C (p : PadicInt p))}) := by
  intro p n _ hn0 hn I hIbot hItop
  have h1 := claim_1_inf p n hn0 hn I
  constructor
  · intro hI
    have h := h1.mp (Or.inr (Or.inr hI))
    rcases h with h | h | ⟨π, hπ⟩ | ⟨π, hπ⟩
    · exact absurd h hIbot
    · exact absurd h hItop
    · exact Or.inl ⟨π, hπ⟩
    · exact Or.inr ⟨π, hπ⟩
  · intro h
    have h2 : I = ⊥ ∨ I = ⊤ ∨ I.IsPrime := h1.mpr (Or.inr (Or.inr h))
    rcases h2 with h | h | h
    · exact absurd h hIbot
    · exact absurd h hItop
    · exact h

-- the three full claims: finite part from W145, p-adic part from above
theorem prove_claim_1 : Audit.A5816.claim_1 := by
  constructor
  · exact claim_1_finite
  · intro p n _ hn0 hn I
    exact claim_1_inf p n hn0 hn I

theorem prove_claim_2 : Audit.A5816.claim_2 := by
  constructor
  · exact claim_2_finite
  · intro p n _ hn0 hn I
    exact claim_2_inf p n hn0 hn I

theorem prove_claim_3 : Audit.A5816.claim_3 := by
  constructor
  · exact claim_3_finite
  · intro p n _ hn0 hn I
    exact claim_3_inf p n hn0 hn I

end Sub.S9319
