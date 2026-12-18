import Mathlib
import Audit.A5956

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S7354

open Audit.A5956

theorem claim4_aux : claim_4 := by
  intro F _ _ ξ hξ hgen n hn lam mu hlam hmu hIso
  classical
  set ξu : Fˣ := Units.mk0 ξ hξ with hξu
  have key : ∀ (a b : F) (ha : a ≠ 0) (hb : b ≠ 0), IsomN n a b →
      Subgroup.closure {Units.mk0 b hb, ξu ^ n} ≤ Subgroup.closure {Units.mk0 a ha, ξu ^ n} := by
    intro a b ha hb hiso
    obtain ⟨φ, hφ⟩ := hiso
    have hwt : ∀ x : QAlg F n b, hamW n a (φ x) = hamW n b x := by
      intro x
      have h := hφ x 0
      simpa using h
    have hXw : hamW n b (Ideal.Quotient.mk (Ideal.span {Polynomial.X ^ n - Polynomial.C b}) Polynomial.X) = 1 := by
      rw [hamW_mk hn]
      by_cases hn1 : n = 1
      · rw [hn1]
        simp only [modPoly, pow_one]
        rw [Polynomial.modByMonic_X_sub_C_eq_C_eval]
        simp [hb]
      · have hn2 : 1 < n := by omega
        rw [modPoly_eq_self_of_natDegree_lt hn (by simpa using hn2)]
        rw [Polynomial.support_X, Finset.card_singleton]
    set y : QAlg F n a := φ (Ideal.Quotient.mk (Ideal.span {Polynomial.X ^ n - Polynomial.C b}) Polynomial.X) with hy
    have hyw : (repOf n a y).support.card = 1 := by
      have h := hwt (Ideal.Quotient.mk (Ideal.span {Polynomial.X ^ n - Polynomial.C b}) Polynomial.X)
      rw [← hy] at h
      exact h.trans hXw
    obtain ⟨j, hj⟩ := Finset.card_eq_one.mp hyw
    have hcoeff : (repOf n a y).coeff j ≠ 0 := by
      rw [← Polynomial.mem_support_iff, hj]
      exact Finset.mem_singleton_self j
    have hrep : repOf n a y = Polynomial.C ((repOf n a y).coeff j) * Polynomial.X ^ j := by
      nth_rewrite 1 [Polynomial.as_sum_support_C_mul_X_pow (repOf n a y)]
      rw [hj, Finset.sum_singleton]
    have hy_eq : y = Ideal.Quotient.mk (Ideal.span {Polynomial.X ^ n - Polynomial.C a})
        (Polynomial.C ((repOf n a y).coeff j) * Polynomial.X ^ j) := by
      conv_lhs => rw [← repOf_spec n a y, hrep]
    have hy_pow1 : y ^ n = algebraMap F (QAlg F n a) (((repOf n a y).coeff j) ^ n * a ^ j) := by
      conv_lhs => rw [hy_eq]
      exact mk_C_mul_X_pow_J_eq (n := n) (lam := a) ((repOf n a y).coeff j) j
    have hy_pow2 : y ^ n = algebraMap F (QAlg F n a) b := by
      rw [hy, ← map_pow, mk_X_pow_eq]
      exact AlgEquiv.commutes φ b
    have hbeq : b = ((repOf n a y).coeff j) ^ n * a ^ j := by
      have h1 : Ideal.Quotient.mk (Ideal.span {Polynomial.X ^ n - Polynomial.C a}) (Polynomial.C b)
          = Ideal.Quotient.mk (Ideal.span {Polynomial.X ^ n - Polynomial.C a})
            (Polynomial.C (((repOf n a y).coeff j) ^ n * a ^ j)) := by
        rw [← algebraMap_quot_C, ← hy_pow2, hy_pow1, algebraMap_quot_C]
      have h2 := eq_of_mk_eq_of_natDegree_lt h1
        (n := n) (lam := a) (p := Polynomial.C b) (q := Polynomial.C _)
        (by rw [Polynomial.natDegree_C]; exact hn) (by rw [Polynomial.natDegree_C]; exact hn)
      exact Polynomial.C_inj.mp h2
    have hmem : Units.mk0 b hb ∈ Subgroup.closure {Units.mk0 a ha, ξu ^ n} := by
      have hbeq' : Units.mk0 b hb = Units.mk0 (((repOf n a y).coeff j) ^ n * a ^ j)
          (mul_ne_zero (pow_ne_zero n hcoeff) (pow_ne_zero j ha)) := by
        apply Units.ext
        simp only [Units.val_mk0]
        exact hbeq
      rw [hbeq']
      have hprod : Units.mk0 (((repOf n a y).coeff j) ^ n * a ^ j)
            (mul_ne_zero (pow_ne_zero n hcoeff) (pow_ne_zero j ha))
          = Units.mk0 ((repOf n a y).coeff j) hcoeff ^ n * Units.mk0 a ha ^ j := by
        apply Units.ext
        simp only [Units.val_mk0, Units.val_mul, Units.val_pow_eq_pow_val]
      rw [hprod]
      have hcn : Units.mk0 ((repOf n a y).coeff j) hcoeff ^ n
          ∈ Subgroup.closure {Units.mk0 a ha, ξu ^ n} := by
        have hzle : Subgroup.zpowers (ξu ^ n) ≤ Subgroup.closure {Units.mk0 a ha, ξu ^ n} := by
          rw [Subgroup.zpowers_eq_closure]
          apply Subgroup.closure_mono
          intro z hz
          rw [Set.mem_singleton_iff] at hz
          rw [hz]
          exact Set.mem_insert_iff.mpr (Or.inr rfl)
        apply hzle
        obtain ⟨e, he⟩ := hgen ((repOf n a y).coeff j) hcoeff
        have hce : Units.mk0 ((repOf n a y).coeff j) hcoeff = ξu ^ e := by
          apply Units.ext
          rw [hξu]
          simp only [Units.val_pow_eq_pow_val, Units.val_mk0]
          exact he
        rw [hce]
        rw [show (ξu ^ e) ^ n = (ξu ^ n) ^ e by rw [← pow_mul, ← pow_mul, mul_comm]]
        exact Subgroup.pow_mem _ (Subgroup.mem_zpowers (ξu ^ n)) e
      exact Subgroup.mul_mem _ hcn (Subgroup.pow_mem _ (Subgroup.subset_closure (by simp)) j)
    rw [Subgroup.closure_le]
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl
    · exact hmem
    · exact Subgroup.subset_closure (Set.mem_insert_iff.mpr (Or.inr rfl))
  refine le_antisymm ?_ ?_
  · exact key mu lam hmu hlam (IsomN.symm hIso)
  · exact key lam mu hlam hmu hIso

theorem solution : claim_5 := by
  intro F _ _ ξ hξ hgen n hn
  classical
  set N : ℕ := Fintype.card F - 1 with hN
  set d : ℕ := Nat.gcd n N with hd
  have hord : orderOf (Units.mk0 ξ hξ) = N := by
    rw [hN]
    exact orderOf_mk0_of_generates hξ hgen
  have hNpos : 0 < N := by
    rw [hN]
    exact Nat.sub_pos_of_lt (Fintype.one_lt_card)
  have hdpos : 0 < d := Nat.gcd_pos_of_pos_right n hNpos
  have hdvdn : d ∣ n := Nat.gcd_dvd_left n N
  have hdvdN : d ∣ N := Nat.gcd_dvd_right n N
  have mk0_pow : ∀ e : ℕ, Units.mk0 (ξ ^ e) (pow_ne_zero e hξ) = (Units.mk0 ξ hξ) ^ e := by
    intro e
    apply Units.ext
    simp only [Units.val_pow_eq_pow_val, Units.val_mk0]
  have isomN_of_closure : ∀ (x y : F) (hx : x ≠ 0) (hy : y ≠ 0),
      Subgroup.closure {Units.mk0 x hx, (Units.mk0 ξ hξ) ^ n} = Subgroup.closure {Units.mk0 y hy, (Units.mk0 ξ hξ) ^ n} →
      IsomN n x y := by
    intro x y hx hy hcl
    obtain ⟨k, a, hkpos, hkcop, ha, hEq, -⟩ := thm_ii_imp_iii' hξ hgen hn hx hy hcl
    exact IsomN.of_iii' hn hx hy hkcop a ha hEq
  refine ⟨(Nat.divisors d).image (fun e => ξ ^ e), ?_, ?_, ?_, ?_⟩
  · intro r hr
    obtain ⟨e, -, rfl⟩ := Finset.mem_image.mp hr
    exact pow_ne_zero e hξ
  · intro r hr s hs hiso
    obtain ⟨e1, he1, rfl⟩ := Finset.mem_image.mp hr
    obtain ⟨e2, he2, rfl⟩ := Finset.mem_image.mp hs
    have h1d : e1 ∣ d := Nat.dvd_of_mem_divisors he1
    have h2d : e2 ∣ d := Nat.dvd_of_mem_divisors he2
    have hcl := claim4_aux F ξ hξ hgen n hn (ξ ^ e1) (ξ ^ e2) (pow_ne_zero _ hξ) (pow_ne_zero _ hξ) hiso
    rw [mk0_pow e1, mk0_pow e2] at hcl
    rw [closure_mk0_pair_eq_zpowers hξ n _ e1 rfl, closure_mk0_pair_eq_zpowers hξ n _ e2 rfl] at hcl
    have h := (Subgroup.zpowers_eq_zpowers_iff' (Units.mk0 ξ hξ) ((Nat.gcd e1 n : ℕ) : ℤ) ((Nat.gcd e2 n : ℕ) : ℤ)).mp hcl
    rw [Int.gcd_natCast_natCast, Int.gcd_natCast_natCast, hord] at h
    rw [Nat.gcd_assoc, Nat.gcd_assoc, ← hd, Nat.gcd_eq_left h1d, Nat.gcd_eq_left h2d] at h
    rw [h]
  · intro r hr
    obtain ⟨e, he⟩ := hgen r hr
    set g : ℕ := Nat.gcd e n with hg
    set e' : ℕ := Nat.gcd g d with he'
    have he'd : e' ∣ d := Nat.gcd_dvd_right g d
    have he'pos : 0 < e' := Nat.gcd_pos_of_pos_right g hdpos
    have he'mem : e' ∈ Nat.divisors d := Nat.mem_divisors.mpr ⟨he'd, by omega⟩
    refine ⟨ξ ^ e', Finset.mem_image.mpr ⟨e', he'mem, rfl⟩, ?_⟩
    apply isomN_of_closure r (ξ ^ e') hr (pow_ne_zero _ hξ)
    have hru : Units.mk0 r hr = (Units.mk0 ξ hξ) ^ e := by
      apply Units.ext
      rw [Units.val_mk0]
      simp only [Units.val_pow_eq_pow_val, Units.val_mk0]
      exact he
    rw [hru, mk0_pow e']
    rw [closure_mk0_pair_eq_zpowers hξ n _ e rfl, closure_mk0_pair_eq_zpowers hξ n _ e' rfl]
    apply (Subgroup.zpowers_eq_zpowers_iff' (Units.mk0 ξ hξ) ((Nat.gcd e n : ℕ) : ℤ) ((Nat.gcd e' n : ℕ) : ℤ)).mpr
    rw [Int.gcd_natCast_natCast, Int.gcd_natCast_natCast, hord]
    have hgN : Nat.gcd g N = e' := by
      have h1 : Nat.gcd g N = Nat.gcd e d := by
        rw [hg, Nat.gcd_assoc, ← hd]
      have h2 : e' = Nat.gcd e d := by
        rw [he', hg, Nat.gcd_assoc, Nat.gcd_eq_right hdvdn]
      rw [h1, h2]
    rw [← hg, hgN, Nat.gcd_eq_left (dvd_trans he'd hdvdn), Nat.gcd_eq_left (dvd_trans he'd hdvdN)]
  · have hinj : Set.InjOn (fun e => ξ ^ e) ↑(Nat.divisors d) := by
      intro e1 he1 e2 he2 heq
      have h1d : e1 ∣ d := Nat.dvd_of_mem_divisors he1
      have h2d : e2 ∣ d := Nat.dvd_of_mem_divisors he2
      have h1pos : 0 < e1 := Nat.pos_of_mem_divisors he1
      have h2pos : 0 < e2 := Nat.pos_of_mem_divisors he2
      have h1le : e1 ≤ N := le_trans (Nat.le_of_dvd hdpos h1d) (Nat.le_of_dvd hNpos hdvdN)
      have h2le : e2 ≤ N := le_trans (Nat.le_of_dvd hdpos h2d) (Nat.le_of_dvd hNpos hdvdN)
      have hu : (Units.mk0 ξ hξ) ^ e1 = (Units.mk0 ξ hξ) ^ e2 := by
        apply Units.ext
        simpa only [Units.val_pow_eq_pow_val, Units.val_mk0] using heq
      have hmod : e1 ≡ e2 [MOD N] := by
        have h := pow_eq_pow_iff_modEq.mp hu
        rwa [hord] at h
      have hmodN : e1 % N = e2 % N := hmod
      rcases eq_or_lt_of_le h1le with h1 | h1
      · rcases eq_or_lt_of_le h2le with h2 | h2
        · rw [h1, h2]
        · rw [h1, Nat.mod_self, Nat.mod_eq_of_lt h2] at hmodN
          omega
      · rw [Nat.mod_eq_of_lt h1] at hmodN
        rcases eq_or_lt_of_le h2le with h2 | h2
        · rw [h2, Nat.mod_self] at hmodN
          omega
        · rw [Nat.mod_eq_of_lt h2] at hmodN
          exact hmodN
    rw [Finset.card_image_of_injOn hinj]

end Sub.S7354
