import Audit.A4197
import Audit.A4197s12
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.Polynomial.Basic

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S6245

private lemma prime_ge_seven_and_odd {p : ℕ} (hp : Nat.Prime p) {ω : ZMod p}
    (hω : IsPrimitiveRoot ω 3) : 7 ≤ p ∧ Odd p := by
  have : Fact p.Prime := ⟨hp⟩
  have hω_ne : ω ≠ 0 := by
    intro h0
    have h1 : (0 : ZMod p) ^ 3 = 1 := by simpa [h0] using hω.pow_eq_one
    norm_num at h1
  let u : (ZMod p)ˣ := Units.mk0 ω hω_ne
  have hu : IsPrimitiveRoot u 3 := by
    rw [IsPrimitiveRoot.iff_def] at hω ⊢
    refine ⟨Units.ext (by simpa [u] using hω.1), fun l hl => hω.2 l ?_⟩
    have := congrArg Units.val hl
    simpa [u] using this
  have hord : orderOf u = 3 := hu.eq_orderOf.symm
  have hdvd : 3 ∣ Fintype.card (ZMod p)ˣ := by
    rw [← hord]
    exact orderOf_dvd_card
  rw [ZMod.card_units_eq_totient, Nat.totient_prime hp] at hdvd
  have hp2 : p ≠ 2 := by
    rintro rfl
    norm_num at hdvd
  have hp3 : p ≠ 3 := by
    rintro rfl
    norm_num at hdvd
  have hp5 : p ≠ 5 := by
    rintro rfl
    norm_num at hdvd
  have hp_ge2 : 2 ≤ p := hp.two_le
  have hp_ge7 : 7 ≤ p := by
    by_contra hlt
    have : p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 6 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl
    · exact hp2 rfl
    · exact hp3 rfl
    · exact absurd hp (by decide)
    · exact hp5 rfl
    · exact absurd hp (by decide)
  exact ⟨hp_ge7, hp.odd_of_ne_two hp2⟩

private lemma pairWeight_eq {p : ℕ} (hp : Nat.Prime p) (hpos : 0 < 3 * p)
    (hn : NeZero (3 * p)) (c : Fin (3 * p) → ZMod p) :
    Audit.A4197.pairWeight c = Audit.A4197s12.pairWeight hpos c := by
  unfold Audit.A4197.pairWeight Audit.A4197.cycShift Audit.A4197s12.pairWeight
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have hidx : (⟨(i.val + 1) % (3 * p), Nat.mod_lt _ (NeZero.pos (3 * p))⟩ : Fin (3 * p)) = i + 1 := by
    ext
    have h1lt : 1 < 3 * p := by
      have := hp.two_le
      omega
    have h1val : (1 : Fin (3 * p)).val = 1 := Nat.mod_eq_of_lt h1lt
    change (i.val + 1) % (3 * p) = (i.val + (1 : Fin (3 * p)).val) % (3 * p)
    rw [h1val]
  rw [hidx, ne_eq, Prod.mk.injEq, not_and_or]

private lemma polyOfVec_coeff {p : ℕ} (c : Fin (3 * p) → ZMod p) (k : ℕ) :
    (Audit.A4197s12.polyOfVec c).coeff k = if hk : k < 3 * p then c ⟨k, hk⟩ else 0 := by
  unfold Audit.A4197s12.polyOfVec
  change Polynomial.lcoeff (ZMod p) k (∑ i : Fin (3 * p), Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)) = _
  rw [map_sum]
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    mul_ite, mul_one, mul_zero]
  split_ifs with hk
  · rw [Finset.sum_eq_single ⟨k, hk⟩]
    · simp
    · intro b _ hb
      have hne : k ≠ b.val := fun h => hb (Fin.ext h.symm)
      simp [hne]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  · apply Finset.sum_eq_zero
    intro b _
    have hne : k ≠ b.val := by omega
    simp [hne]

private lemma polyOfVec_injective {p : ℕ} :
    Function.Injective (Audit.A4197s12.polyOfVec (p := p)) := by
  intro c1 c2 h
  ext i
  have hc := congrArg (fun f => f.coeff i.val) h
  simpa only [polyOfVec_coeff, i.isLt, dite_true] using hc

private lemma polyOfVec_degree_lt {p : ℕ} (c : Fin (3 * p) → ZMod p) :
    (Audit.A4197s12.polyOfVec c).degree < (3 * p : ℕ) := by
  rw [Polynomial.degree_lt_iff_coeff_zero]
  intro m hm
  simp [polyOfVec_coeff, not_lt_of_ge hm]

private lemma polyOfVec_of_degree_lt {p : ℕ} (f : Polynomial (ZMod p))
    (hf : f.degree < (3 * p : ℕ)) :
    Audit.A4197s12.polyOfVec (fun i : Fin (3 * p) => f.coeff i.val) = f := by
  ext k
  rw [polyOfVec_coeff]
  split_ifs with hk
  · rfl
  · exact (Polynomial.coeff_eq_zero_of_degree_lt (lt_of_lt_of_le hf (Nat.cast_le.mpr (le_of_not_gt hk)))).symm

private lemma dvd_X_pow_sub_X_pow_mod {p : ℕ} (n : ℕ) (a : ℕ) :
    (Polynomial.X ^ n - 1 : Polynomial (ZMod p)) ∣ Polynomial.X ^ (a % n) - Polynomial.X ^ a := by
  have hdiv : (Polynomial.X : Polynomial (ZMod p)) ^ a =
      Polynomial.X ^ (a % n) * (Polynomial.X ^ n) ^ (a / n) := by
    rw [← pow_mul, ← pow_add, Nat.mod_add_div]
  rw [hdiv]
  have hfac : (Polynomial.X : Polynomial (ZMod p)) ^ (a % n) -
      Polynomial.X ^ (a % n) * (Polynomial.X ^ n) ^ (a / n) =
      -(Polynomial.X ^ (a % n) * ((Polynomial.X ^ n) ^ (a / n) - (1 : Polynomial (ZMod p)) ^ (a / n))) := by
    simp only [one_pow]
    ring
  rw [hfac]
  exact dvd_neg.mpr (dvd_mul_of_dvd_right (sub_dvd_pow_sub_pow (Polynomial.X ^ n) 1 (a / n)) _)

private lemma polyOfVec_cycConv_mod {p : ℕ} (hn : NeZero (3 * p)) (q g : Fin (3 * p) → ZMod p) :
    (Polynomial.X ^ (3 * p) - 1 : Polynomial (ZMod p)) ∣
      Audit.A4197s12.polyOfVec (Audit.A4197.cycConv q g) -
        Audit.A4197s12.polyOfVec q * Audit.A4197s12.polyOfVec g := by
  have h1 : Audit.A4197s12.polyOfVec (Audit.A4197.cycConv q g) =
      ∑ j : Fin (3 * p), ∑ i : Fin (3 * p),
        Polynomial.C (q j * g i) * Polynomial.X ^ ((i.val + j.val) % (3 * p)) := by
    unfold Audit.A4197s12.polyOfVec Audit.A4197.cycConv
    simp_rw [map_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    refine Finset.sum_bij (fun k _ => k - j)
      (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => sub_left_inj.mp h)
      (fun i _ => ⟨i + j, Finset.mem_univ _, add_sub_cancel_right i j⟩) ?_
    intro k _
    have hidx : (⟨(k.val + 3 * p - j.val) % (3 * p), Nat.mod_lt _ (NeZero.pos (3 * p))⟩ : Fin (3 * p)) =
        k - j := by
      ext
      change (k.val + 3 * p - j.val) % (3 * p) = (3 * p - j.val + k.val) % (3 * p)
      congr 1
      have hj := j.isLt
      omega
    have hexp : ((k - j).val + j.val) % (3 * p) = k.val := by
      have hv := congrArg Fin.val (sub_add_cancel k j)
      rwa [Fin.val_add] at hv
    rw [hidx, hexp]
  have h2 : Audit.A4197s12.polyOfVec q * Audit.A4197s12.polyOfVec g =
      ∑ j : Fin (3 * p), ∑ i : Fin (3 * p),
        Polynomial.C (q j * g i) * Polynomial.X ^ (i.val + j.val) := by
    unfold Audit.A4197s12.polyOfVec
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_mul, pow_add]
    ring
  rw [h1, h2, ← Finset.sum_sub_distrib]
  apply Finset.dvd_sum
  intro j _
  rw [← Finset.sum_sub_distrib]
  apply Finset.dvd_sum
  intro i _
  rw [← mul_sub]
  exact dvd_mul_of_dvd_right (dvd_X_pow_sub_X_pow_mod (3 * p) (i.val + j.val)) _

private lemma polyOfVec_cycPow_mod {p : ℕ} (hn : NeZero (3 * p)) (g : Fin (3 * p) → ZMod p) (k : ℕ) :
    (Polynomial.X ^ (3 * p) - 1 : Polynomial (ZMod p)) ∣
      Audit.A4197s12.polyOfVec (Audit.A4197.cycPow g k) - (Audit.A4197s12.polyOfVec g) ^ k := by
  induction k with
  | zero =>
    have h0 : Audit.A4197s12.polyOfVec (Audit.A4197.cycPow g 0) = 1 := by
      ext m
      rw [polyOfVec_coeff]
      unfold Audit.A4197.cycPow
      cases m with
      | zero =>
        simp [NeZero.pos (3 * p)]
      | succ m' =>
        by_cases hm : m' + 1 < 3 * p <;> simp [hm, Polynomial.coeff_one]
    rw [h0, pow_zero, sub_self]
    exact dvd_zero _
  | succ k ih =>
    unfold Audit.A4197.cycPow
    have hstep := polyOfVec_cycConv_mod hn (Audit.A4197.cycPow g k) g
    have hmul : (Polynomial.X ^ (3 * p) - 1 : Polynomial (ZMod p)) ∣
        (Audit.A4197s12.polyOfVec (Audit.A4197.cycPow g k) - (Audit.A4197s12.polyOfVec g) ^ k) *
          Audit.A4197s12.polyOfVec g :=
      dvd_mul_of_dvd_left ih _
    have hadd := dvd_add hstep hmul
    convert hadd using 1
    rw [pow_succ]
    ring

private lemma polyOfVec_vecXSub {p : ℕ} (hp : Nat.Prime p) (a : ZMod p) :
    Audit.A4197s12.polyOfVec (Audit.A4197.vecXSub (n := 3 * p) a) = Polynomial.X - Polynomial.C a := by
  have h2 : 2 ≤ 3 * p := by have := hp.two_le; omega
  ext k
  rw [polyOfVec_coeff]
  unfold Audit.A4197.vecXSub
  cases k with
  | zero =>
    have h0 : 0 < 3 * p := by omega
    simp [h0]
  | succ k' =>
    cases k' with
    | zero =>
      have h1 : 1 < 3 * p := by omega
      simp [h1]
    | succ k'' =>
      by_cases hk : k'' + 2 < 3 * p <;> simp [hk, Polynomial.coeff_X]

private lemma polyOfVec_gen3p_mod {p : ℕ} (hp : Nat.Prime p) (hn : NeZero (3 * p))
    (ω : ZMod p) (r1 r2 r3 : ℕ) :
    (Polynomial.X ^ (3 * p) - 1 : Polynomial (ZMod p)) ∣
      Audit.A4197s12.polyOfVec (Audit.A4197.gen3p (n := 3 * p) r1 r2 r3 ω) -
        Audit.A4197s12.genPoly ω r1 r2 r3 := by
  set M : Polynomial (ZMod p) := Polynomial.X ^ (3 * p) - 1
  unfold Audit.A4197.gen3p Audit.A4197s12.genPoly
  have hp1 : M ∣ Audit.A4197s12.polyOfVec (Audit.A4197.cycPow (Audit.A4197.vecXSub (n := 3 * p) 1) r1) -
      (Polynomial.X - 1) ^ r1 := by
    have h := polyOfVec_cycPow_mod hn (Audit.A4197.vecXSub (n := 3 * p) 1) r1
    rwa [polyOfVec_vecXSub hp, map_one] at h
  have hp2 : M ∣ Audit.A4197s12.polyOfVec (Audit.A4197.cycPow (Audit.A4197.vecXSub (n := 3 * p) ω) r2) -
      (Polynomial.X - Polynomial.C ω) ^ r2 := by
    have h := polyOfVec_cycPow_mod hn (Audit.A4197.vecXSub (n := 3 * p) ω) r2
    rwa [polyOfVec_vecXSub hp] at h
  have hp3 : M ∣ Audit.A4197s12.polyOfVec (Audit.A4197.cycPow (Audit.A4197.vecXSub (n := 3 * p) (ω ^ 2)) r3) -
      (Polynomial.X - Polynomial.C (ω ^ 2)) ^ r3 := by
    have h := polyOfVec_cycPow_mod hn (Audit.A4197.vecXSub (n := 3 * p) (ω ^ 2)) r3
    rwa [polyOfVec_vecXSub hp] at h
  set v1 := Audit.A4197.cycPow (Audit.A4197.vecXSub (n := 3 * p) (1 : ZMod p)) r1
  set v2 := Audit.A4197.cycPow (Audit.A4197.vecXSub (n := 3 * p) ω) r2
  set v3 := Audit.A4197.cycPow (Audit.A4197.vecXSub (n := 3 * p) (ω ^ 2)) r3
  have hc1 := polyOfVec_cycConv_mod hn v1 v2
  have hc2 := polyOfVec_cycConv_mod hn (Audit.A4197.cycConv v1 v2) v3
  have h12 : M ∣ Audit.A4197s12.polyOfVec (Audit.A4197.cycConv v1 v2) -
      (Polynomial.X - 1) ^ r1 * (Polynomial.X - Polynomial.C ω) ^ r2 := by
    have hA := dvd_add hc1 (dvd_mul_of_dvd_left hp1 (Audit.A4197s12.polyOfVec v2))
    have hB := dvd_add hA (dvd_mul_of_dvd_right hp2 ((Polynomial.X - 1) ^ r1))
    convert hB using 1
    ring
  have h123 : M ∣ Audit.A4197s12.polyOfVec (Audit.A4197.cycConv (Audit.A4197.cycConv v1 v2) v3) -
      (Polynomial.X - 1) ^ r1 * (Polynomial.X - Polynomial.C ω) ^ r2 *
        (Polynomial.X - Polynomial.C (ω ^ 2)) ^ r3 := by
    have hA := dvd_add hc2 (dvd_mul_of_dvd_left h12 (Audit.A4197s12.polyOfVec v3))
    have hB := dvd_add hA (dvd_mul_of_dvd_right hp3 ((Polynomial.X - 1) ^ r1 * (Polynomial.X - Polynomial.C ω) ^ r2))
    convert hB using 1
    ring
  exact h123

private lemma genPoly_dvd_X_pow_sub_one {p : ℕ} (hp : Nat.Prime p) {ω : ZMod p}
    (hω : IsPrimitiveRoot ω 3) {r1 r2 r3 : ℕ} (h1 : r1 ≤ p) (h2 : r2 ≤ p) (h3 : r3 ≤ p) :
    Audit.A4197s12.genPoly ω r1 r2 r3 ∣ (Polynomial.X ^ (3 * p) - 1 : Polynomial (ZMod p)) := by
  have : Fact p.Prime := ⟨hp⟩
  have hodd : Odd p := (prime_ge_seven_and_odd hp hω).2
  have hcube : ω ^ 3 = 1 := hω.pow_eq_one
  have hne1 : ω ≠ 1 := hω.ne_one (by decide : 1 < 3)
  have hsum : 1 + ω + ω ^ 2 = 0 := by
    have hmul : (ω - 1) * (1 + ω + ω ^ 2) = 0 := by
      have : (ω - 1) * (1 + ω + ω ^ 2) = ω ^ 3 - 1 := by ring
      rw [this, hcube, sub_self]
    exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hne1)
  have hsum2 : ω + ω ^ 2 + ω ^ 3 = 0 := by
    rw [hcube]
    linear_combination hsum
  have hfac3 : (Polynomial.X - 1) * (Polynomial.X - Polynomial.C ω) *
      (Polynomial.X - Polynomial.C (ω ^ 2)) = (Polynomial.X ^ 3 - 1 : Polynomial (ZMod p)) := by
    have hCsum : Polynomial.C (1 + ω + ω ^ 2) = (0 : Polynomial (ZMod p)) := by rw [hsum, map_zero]
    have hCsum2 : Polynomial.C (ω + ω ^ 2 + ω ^ 3) = (0 : Polynomial (ZMod p)) := by rw [hsum2, map_zero]
    have hCcube : Polynomial.C (ω ^ 3) = (1 : Polynomial (ZMod p)) := by rw [hcube, map_one]
    have hrew : (Polynomial.X - 1) * (Polynomial.X - Polynomial.C ω) *
        (Polynomial.X - Polynomial.C (ω ^ 2)) =
        Polynomial.X ^ 3 - Polynomial.C (1 + ω + ω ^ 2) * Polynomial.X ^ 2 +
        Polynomial.C (ω + ω ^ 2 + ω ^ 3) * Polynomial.X - Polynomial.C (ω ^ 3) := by
      simp only [map_add, map_one, map_pow]
      ring
    rw [hrew, hCsum, hCsum2, hCcube]
    ring
  have hpow : (Polynomial.X ^ 3 - 1 : Polynomial (ZMod p)) ^ p = Polynomial.X ^ (3 * p) - 1 := by
    rw [sub_eq_add_neg, add_pow_char, ← pow_mul, hodd.neg_one_pow, ← sub_eq_add_neg]
  rw [← hpow, ← hfac3, mul_pow, mul_pow]
  unfold Audit.A4197s12.genPoly
  exact mul_dvd_mul (mul_dvd_mul (pow_dvd_pow _ h1) (pow_dvd_pow _ h2)) (pow_dvd_pow _ h3)

private lemma mem_codeOf_iff_inCode3p {p : ℕ} (hp : Nat.Prime p) (hn : NeZero (3 * p))
    {ω : ZMod p} (hω : IsPrimitiveRoot ω 3) {r1 r2 r3 : ℕ}
    (h1 : r1 ≤ p) (h2 : r2 ≤ p) (h3 : r3 ≤ p) (c : Fin (3 * p) → ZMod p) :
    c ∈ Audit.A4197.codeOf (Audit.A4197.gen3p (n := 3 * p) r1 r2 r3 ω) ↔
      Audit.A4197s12.inCode3p ω r1 r2 r3 c := by
  have : Fact p.Prime := ⟨hp⟩
  set M : Polynomial (ZMod p) := Polynomial.X ^ (3 * p) - 1
  set g := Audit.A4197.gen3p (n := 3 * p) r1 r2 r3 ω
  set G := Audit.A4197s12.genPoly ω r1 r2 r3
  have hGM : G ∣ M := genPoly_dvd_X_pow_sub_one hp hω h1 h2 h3
  have hgG : M ∣ Audit.A4197s12.polyOfVec g - G := polyOfVec_gen3p_mod hp hn ω r1 r2 r3
  have hM_monic : M.Monic := Polynomial.monic_X_pow_sub_C 1 (NeZero.ne (3 * p))
  have hM_deg : M.degree = (3 * p : ℕ) := Polynomial.degree_X_pow_sub_C (NeZero.pos (3 * p)) 1
  constructor
  · rintro ⟨q, rfl⟩
    unfold Audit.A4197s12.inCode3p
    have hconv := polyOfVec_cycConv_mod hn q g
    have hdiff : G ∣ Audit.A4197s12.polyOfVec (Audit.A4197.cycConv q g) - Audit.A4197s12.polyOfVec q * G := by
      have hA := dvd_trans hGM hconv
      have hB := dvd_mul_of_dvd_right (dvd_trans hGM hgG) (Audit.A4197s12.polyOfVec q)
      have hC := dvd_add hA hB
      convert hC using 1
      ring
    have hmul : G ∣ Audit.A4197s12.polyOfVec q * G := dvd_mul_left G _
    have hres := dvd_add hdiff hmul
    simpa only [sub_add_cancel] using hres
  · intro hdiv
    unfold Audit.A4197s12.inCode3p at hdiv
    obtain ⟨Q, hQ⟩ := hdiv
    set R := Q %ₘ M
    have hRdeg : R.degree < (3 * p : ℕ) := by
      rw [← hM_deg]
      exact Polynomial.degree_modByMonic_lt Q hM_monic
    let q : Fin (3 * p) → ZMod p := fun i => R.coeff i.val
    have hq : Audit.A4197s12.polyOfVec q = R := polyOfVec_of_degree_lt R hRdeg
    refine ⟨q, ?_⟩
    have hQR : M ∣ R - Q := by
      refine ⟨-(Q /ₘ M), ?_⟩
      have hdiv_eq := Polynomial.modByMonic_add_div Q M
      linear_combination hdiv_eq
    have hconv := polyOfVec_cycConv_mod hn q g
    have hdiffM : M ∣ Audit.A4197s12.polyOfVec (Audit.A4197.cycConv q g) - Audit.A4197s12.polyOfVec c := by
      have hA := dvd_add hconv (dvd_mul_of_dvd_right hgG (Audit.A4197s12.polyOfVec q))
      have hB := dvd_add hA (dvd_mul_of_dvd_left hQR G)
      convert hB using 1
      rw [hq, hQ]
      ring
    have hdeg_diff : (Audit.A4197s12.polyOfVec (Audit.A4197.cycConv q g) - Audit.A4197s12.polyOfVec c).degree <
        M.degree := by
      rw [hM_deg]
      exact lt_of_le_of_lt (Polynomial.degree_sub_le _ _)
        (max_lt (polyOfVec_degree_lt _) (polyOfVec_degree_lt _))
    have hzero : Audit.A4197s12.polyOfVec (Audit.A4197.cycConv q g) - Audit.A4197s12.polyOfVec c = 0 := by
      by_contra hne
      have hle := Polynomial.degree_le_of_dvd hdiffM hne
      exact not_lt_of_ge hle hdeg_diff
    exact (polyOfVec_injective (sub_eq_zero.mp hzero)).symm

private lemma pairMinEq_iff_minPairDistIs {p : ℕ} (hp : Nat.Prime p) (hpos : 0 < 3 * p)
    (hn : NeZero (3 * p)) {ω : ZMod p} (hω : IsPrimitiveRoot ω 3)
    {r1 r2 r3 d : ℕ} (h1 : r1 ≤ p) (h2 : r2 ≤ p) (h3 : r3 ≤ p) :
    Audit.A4197.pairMinEq (Audit.A4197.codeOf (Audit.A4197.gen3p (n := 3 * p) r1 r2 r3 ω)) d ↔
      Audit.A4197s12.minPairDistIs p hpos ω r1 r2 r3 d := by
  unfold Audit.A4197.pairMinEq Audit.A4197s12.minPairDistIs
  have hmem := mem_codeOf_iff_inCode3p hp hn hω h1 h2 h3
  have hwt := pairWeight_eq hp hpos hn
  constructor
  · rintro ⟨hmin, ⟨c, hc, hne, hcard⟩⟩
    refine ⟨⟨c, (hmem c).mp hc, hne, by rwa [← hwt c]⟩, ?_⟩
    intro c' hc' hne'
    rw [← hwt c']
    exact hmin c' ((hmem c').mpr hc') hne'
  · rintro ⟨⟨c, hc, hne, hcard⟩, hmin⟩
    refine ⟨?_, ⟨c, (hmem c).mpr hc, hne, by rwa [hwt c]⟩⟩
    intro c' hc' hne'
    rw [hwt c']
    exact hmin c' ((hmem c').mp hc') hne'

private def swapVec {p : ℕ} [NeZero (3 * p)] (ω : ZMod p) (c : Fin (3 * p) → ZMod p) :
    Fin (3 * p) → ZMod p :=
  fun i => ω ^ ((-i : Fin (3 * p)).val) * c (-i)

private lemma swapVec_zero {p : ℕ} [NeZero (3 * p)] (ω : ZMod p) :
    swapVec ω (0 : Fin (3 * p) → ZMod p) = 0 := by
  funext i
  simp [swapVec]

private lemma swapVec_invol {p : ℕ} [NeZero (3 * p)] {ω : ZMod p}
    (hω : IsPrimitiveRoot ω 3) (c : Fin (3 * p) → ZMod p) :
    swapVec ω (swapVec ω c) = c := by
  funext i
  unfold swapVec
  rw [neg_neg, ← mul_assoc, ← pow_add]
  have hdvd : 3 ∣ ((-i : Fin (3 * p)).val + i.val) := by
    by_cases hi : i = 0
    · subst hi
      simp
    · have hneg : (-i : Fin (3 * p)).val = 3 * p - i.val := by
        rw [Fin.val_neg]
        simp [hi]
      rw [hneg]
      have hlt : i.val < 3 * p := i.isLt
      have heq : 3 * p - i.val + i.val = 3 * p := Nat.sub_add_cancel (le_of_lt hlt)
      rw [heq]
      exact dvd_mul_right 3 p
  obtain ⟨k, hk⟩ := hdvd
  rw [hk, pow_mul, hω.pow_eq_one, one_pow, one_mul]

private lemma swapVec_pairWeight {p : ℕ} (hp : Nat.Prime p) (hpos : 0 < 3 * p)
    [NeZero (3 * p)] {ω : ZMod p} (hω : IsPrimitiveRoot ω 3) (c : Fin (3 * p) → ZMod p) :
    Audit.A4197s12.pairWeight hpos (swapVec ω c) = Audit.A4197s12.pairWeight hpos c := by
  have : Fact p.Prime := ⟨hp⟩
  have hω_ne : ω ≠ 0 := by
    intro h0
    have h1 : (0 : ZMod p) ^ 3 = 1 := by simpa [h0] using hω.pow_eq_one
    norm_num at h1
  unfold Audit.A4197s12.pairWeight
  refine Finset.card_bij (fun i _ => -(i + 1)) ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    have hadd : -(i + 1) + 1 = -i := by abel
    rw [hadd]
    unfold swapVec at hi
    rcases hi with h1 | h2
    · exact Or.inr (right_ne_zero_of_mul h1)
    · exact Or.inl (right_ne_zero_of_mul h2)
  · intro i1 _ i2 _ hEq
    have h1 : i1 + 1 = i2 + 1 := neg_inj.mp hEq
    exact add_right_cancel h1
  · intro j hj
    refine ⟨-(j + 1), ?_, by abel⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    have hadd : -(j + 1) + 1 = -j := by abel
    rw [hadd]
    unfold swapVec
    rw [neg_neg, neg_neg]
    rcases hj with h1 | h2
    · exact Or.inr (mul_ne_zero (pow_ne_zero _ hω_ne) h1)
    · exact Or.inl (mul_ne_zero (pow_ne_zero _ hω_ne) h2)

private lemma swapVec_inCode3p {p : ℕ} (hp : Nat.Prime p) [NeZero (3 * p)]
    {ω : ZMod p} (hω : IsPrimitiveRoot ω 3) {r1 r2 r3 : ℕ}
    (h1 : r1 ≤ p) (h2 : r2 ≤ p) (h3 : r3 ≤ p) {c : Fin (3 * p) → ZMod p}
    (hc : Audit.A4197s12.inCode3p ω r1 r2 r3 c) :
    Audit.A4197s12.inCode3p ω r2 r1 r3 (swapVec ω c) := by
  have : Fact p.Prime := ⟨hp⟩
  let n := 3 * p
  have hn_pos : 0 < n := NeZero.pos (3 * p)
  set M : Polynomial (ZMod p) := Polynomial.X ^ n - 1
  set ψ : Polynomial (ZMod p) →+* Polynomial (ZMod p) :=
    (Polynomial.aeval (Polynomial.C ω * Polynomial.X ^ (n - 1))).toRingHom
  have hψ_poly : M ∣ ψ (Audit.A4197s12.polyOfVec c) - Audit.A4197s12.polyOfVec (swapVec ω c) := by
    have hLHS : ψ (Audit.A4197s12.polyOfVec c) =
        ∑ i : Fin n, Polynomial.C (ω ^ i.val * c i) * Polynomial.X ^ (i.val * (n - 1)) := by
      unfold Audit.A4197s12.polyOfVec
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro i _
      simp only [ψ, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul, map_pow,
        Polynomial.aeval_C, Polynomial.aeval_X, Polynomial.algebraMap_eq, mul_pow, ← pow_mul]
      ring
    have hRHS : Audit.A4197s12.polyOfVec (swapVec ω c) =
        ∑ i : Fin n, Polynomial.C (ω ^ i.val * c i) * Polynomial.X ^ ((-i : Fin n).val) := by
      unfold Audit.A4197s12.polyOfVec swapVec
      refine Finset.sum_bij (fun i _ => -i) (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => neg_inj.mp h) (fun j _ => ⟨-j, Finset.mem_univ _, neg_neg j⟩) ?_
      intro i _
      rw [neg_neg]
    rw [hLHS, hRHS, ← Finset.sum_sub_distrib]
    apply Finset.dvd_sum
    intro i _
    rw [← mul_sub]
    apply dvd_mul_of_dvd_right
    have hmod : (i.val * (n - 1)) % n = (-i : Fin n).val := by
      by_cases hi : i = 0
      · subst hi
        simp
      · have hi_val : i.val ≠ 0 := fun h => hi (Fin.ext h)
        have hneg : (-i : Fin n).val = n - i.val := by
          rw [Fin.val_neg]
          simp [hi]
        rw [hneg]
        have hlt : i.val < n := i.isLt
        have hEq : i.val * (n - 1) = (n - i.val) + (i.val - 1) * n := by
          zify [le_of_lt hlt, Nat.one_le_iff_ne_zero.mpr hi_val, hn_pos]
          ring
        rw [hEq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    have hd := dvd_X_pow_sub_X_pow_mod (p := p) n (i.val * (n - 1))
    rw [hmod] at hd
    have hneg_d := dvd_neg.mpr hd
    simpa only [neg_sub] using hneg_d
  have hω_ne : ω ≠ 0 := by
    intro h0
    have h1' : (0 : ZMod p) ^ 3 = 1 := by simpa [h0] using hω.pow_eq_one
    norm_num at h1'
  have hG2M : Audit.A4197s12.genPoly ω r2 r1 r3 ∣ M :=
    genPoly_dvd_X_pow_sub_one hp hω h2 h1 h3
  have hcop : ∀ α : ZMod p, α ≠ 0 →
      IsCoprime (Polynomial.X : Polynomial (ZMod p)) (Polynomial.X - Polynomial.C α) := by
    intro α hα
    refine ⟨Polynomial.C α⁻¹, -Polynomial.C α⁻¹, ?_⟩
    have hmul : Polynomial.C α⁻¹ * Polynomial.C α = (1 : Polynomial (ZMod p)) := by
      rw [← map_mul, inv_mul_cancel₀ hα, map_one]
    linear_combination hmul
  have hcopG : IsCoprime (Polynomial.X ^ (r1 + r2 + r3) : Polynomial (ZMod p))
      (Audit.A4197s12.genPoly ω r2 r1 r3) := by
    unfold Audit.A4197s12.genPoly
    have hc1 : IsCoprime (Polynomial.X : Polynomial (ZMod p)) (Polynomial.X - 1) := by
      simpa using hcop 1 one_ne_zero
    have hc2 : IsCoprime (Polynomial.X : Polynomial (ZMod p)) (Polynomial.X - Polynomial.C ω) :=
      hcop ω hω_ne
    have hc3 : IsCoprime (Polynomial.X : Polynomial (ZMod p)) (Polynomial.X - Polynomial.C (ω ^ 2)) :=
      hcop (ω ^ 2) (pow_ne_zero 2 hω_ne)
    exact ((hc1.pow_right.mul_right hc2.pow_right).mul_right hc3.pow_right).pow_left
  have hXψ : ∀ α : ZMod p, Polynomial.X * ψ (Polynomial.X - Polynomial.C α) =
      Polynomial.C ω * M + (Polynomial.C ω - Polynomial.C α * Polynomial.X) := by
    intro α
    simp only [ψ, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_sub, Polynomial.aeval_X,
      Polynomial.aeval_C, Polynomial.algebraMap_eq]
    have hXn : Polynomial.X * Polynomial.X ^ (n - 1) = (Polynomial.X : Polynomial (ZMod p)) ^ n := by
      rw [← pow_succ', Nat.sub_add_cancel hn_pos]
    have hM : M = Polynomial.X ^ n - 1 := rfl
    linear_combination Polynomial.C ω * hXn - Polynomial.C ω * hM
  have hf1 : (Polynomial.X - Polynomial.C ω) ∣ Polynomial.X * ψ (Polynomial.X - 1) := by
    have h := hXψ 1
    rw [map_one] at h
    rw [h]
    have hM1 : (Polynomial.X - Polynomial.C ω) ∣ M := by
      have := genPoly_dvd_X_pow_sub_one hp hω (r1 := 0) (r2 := 1) (r3 := 0)
        (Nat.zero_le p) hp.one_le (Nat.zero_le p)
      simpa [Audit.A4197s12.genPoly] using this
    have h2' : (Polynomial.X - Polynomial.C ω) ∣ (Polynomial.C ω - 1 * Polynomial.X) := by
      refine ⟨-1, ?_⟩
      ring
    exact dvd_add (dvd_mul_of_dvd_right hM1 _) h2'
  have hf2 : (Polynomial.X - 1) ∣ Polynomial.X * ψ (Polynomial.X - Polynomial.C ω) := by
    have h := hXψ ω
    rw [h]
    have hM2 : (Polynomial.X - 1) ∣ M := by
      have := genPoly_dvd_X_pow_sub_one hp hω (r1 := 1) (r2 := 0) (r3 := 0)
        hp.one_le (Nat.zero_le p) (Nat.zero_le p)
      simpa [Audit.A4197s12.genPoly] using this
    have h2' : (Polynomial.X - 1) ∣ (Polynomial.C ω - Polynomial.C ω * Polynomial.X) := by
      refine ⟨-Polynomial.C ω, ?_⟩
      ring
    exact dvd_add (dvd_mul_of_dvd_right hM2 _) h2'
  have hf3 : (Polynomial.X - Polynomial.C (ω ^ 2)) ∣ Polynomial.X * ψ (Polynomial.X - Polynomial.C (ω ^ 2)) := by
    have h := hXψ (ω ^ 2)
    rw [h]
    have hM3 : (Polynomial.X - Polynomial.C (ω ^ 2)) ∣ M := by
      have := genPoly_dvd_X_pow_sub_one hp hω (r1 := 0) (r2 := 0) (r3 := 1)
        (Nat.zero_le p) (Nat.zero_le p) hp.one_le
      simpa [Audit.A4197s12.genPoly] using this
    have hω4 : ω ^ 2 * ω ^ 2 = ω := by
      have : ω ^ 2 * ω ^ 2 = ω ^ 3 * ω := by ring
      rw [this, hω.pow_eq_one, one_mul]
    have h2' : (Polynomial.X - Polynomial.C (ω ^ 2)) ∣
        (Polynomial.C ω - Polynomial.C (ω ^ 2) * Polynomial.X) := by
      refine ⟨-Polynomial.C (ω ^ 2), ?_⟩
      have hC : Polynomial.C (ω ^ 2) * Polynomial.C (ω ^ 2) = Polynomial.C ω := by
        rw [← map_mul, hω4]
      linear_combination -hC
    exact dvd_add (dvd_mul_of_dvd_right hM3 _) h2'
  have hGψ : Audit.A4197s12.genPoly ω r2 r1 r3 ∣ ψ (Audit.A4197s12.genPoly ω r1 r2 r3) := by
    have hmul : Audit.A4197s12.genPoly ω r2 r1 r3 ∣
        Polynomial.X ^ (r1 + r2 + r3) * ψ (Audit.A4197s12.genPoly ω r1 r2 r3) := by
      have h1p := pow_dvd_pow_of_dvd hf1 r1
      have h2p := pow_dvd_pow_of_dvd hf2 r2
      have h3p := pow_dvd_pow_of_dvd hf3 r3
      have hprod := mul_dvd_mul (mul_dvd_mul h2p h1p) h3p
      have hEq : Polynomial.X ^ (r1 + r2 + r3) * ψ (Audit.A4197s12.genPoly ω r1 r2 r3) =
          (Polynomial.X * ψ (Polynomial.X - Polynomial.C ω)) ^ r2 *
            (Polynomial.X * ψ (Polynomial.X - 1)) ^ r1 *
            (Polynomial.X * ψ (Polynomial.X - Polynomial.C (ω ^ 2))) ^ r3 := by
        unfold Audit.A4197s12.genPoly
        rw [map_mul, map_mul, map_pow, map_pow, map_pow, mul_pow, mul_pow, mul_pow, pow_add, pow_add]
        ring
      rw [hEq]
      exact hprod
    exact hcopG.symm.dvd_of_dvd_mul_left hmul
  unfold Audit.A4197s12.inCode3p at hc ⊢
  have h1' : Audit.A4197s12.genPoly ω r2 r1 r3 ∣ ψ (Audit.A4197s12.polyOfVec c) :=
    dvd_trans hGψ (map_dvd ψ hc)
  have h2' : Audit.A4197s12.genPoly ω r2 r1 r3 ∣
      ψ (Audit.A4197s12.polyOfVec c) - Audit.A4197s12.polyOfVec (swapVec ω c) :=
    dvd_trans hG2M hψ_poly
  have h3' := dvd_sub h1' h2'
  simpa only [sub_sub_cancel] using h3'

private lemma minPairDistIs_swap12 {p : ℕ} (hp : Nat.Prime p) (hpos : 0 < 3 * p)
    [NeZero (3 * p)] {ω : ZMod p} (hω : IsPrimitiveRoot ω 3)
    {r1 r2 r3 d : ℕ} (h1 : r1 ≤ p) (h2 : r2 ≤ p) (h3 : r3 ≤ p) :
    Audit.A4197s12.minPairDistIs p hpos ω r1 r2 r3 d →
      Audit.A4197s12.minPairDistIs p hpos ω r2 r1 r3 d := by
  rintro ⟨⟨c, hc, hne, hwt⟩, hmin⟩
  refine ⟨⟨swapVec ω c, swapVec_inCode3p hp hω h1 h2 h3 hc, ?_, ?_⟩, ?_⟩
  · intro h0
    apply hne
    have h' := congrArg (swapVec ω) h0
    rw [swapVec_invol hω, swapVec_zero] at h'
    exact h'
  · rw [swapVec_pairWeight hp hpos hω, hwt]
  · intro c' hc' hne'
    have hc1 := swapVec_inCode3p hp hω h2 h1 h3 hc'
    have hne1 : swapVec ω c' ≠ 0 := by
      intro h0
      apply hne'
      have h' := congrArg (swapVec ω) h0
      rw [swapVec_invol hω, swapVec_zero] at h'
      exact h'
    have hle := hmin (swapVec ω c') hc1 hne1
    rwa [swapVec_pairWeight hp hpos hω] at hle

theorem solution : Audit.A4197.claim_12 ↔ Audit.A4197s12.claim_1 := by
  constructor
  · intro h p hp ω hω
    dsimp only
    intro r1 r2 hr1_lo hr1_hi hr2_lo hr2_hi
    have : Fact p.Prime := ⟨hp⟩
    have h7odd := prime_ge_seven_and_odd hp hω
    have hpos : 0 < 3 * p := Nat.mul_pos (by decide) hp.pos
    have hn : NeZero (3 * p) := ⟨Nat.ne_of_gt hpos⟩
    by_cases hle : r2 ≤ r1
    · exact (pairMinEq_iff_minPairDistIs hp hpos hn hω (by omega) (by omega) (by omega)).mp
        (h p hp h7odd.2 ω hω hn r1 r2 hr1_lo (by omega) hr2_lo (by omega) hle)
    · have hsw := (pairMinEq_iff_minPairDistIs hp hpos hn hω (by omega) (by omega) (by omega)).mp
        (h p hp h7odd.2 ω hω hn r2 r1 (by omega) (by omega) (by omega) (by omega) (by omega))
      exact minPairDistIs_swap12 hp hpos hω (by omega) (by omega) (by omega) hsw
  · intro h p _ hp _ ω hω hn r1 r2 hr1_lo hr1p hr2_lo hr2p _
    have hpos : 0 < 3 * p := Nat.mul_pos (by decide) hp.pos
    have h7odd := prime_ge_seven_and_odd hp hω
    exact (pairMinEq_iff_minPairDistIs hp hpos hn hω (by omega) (by omega) (by omega)).mpr
      (h p hp ω hω r1 r2 hr1_lo (by omega) hr2_lo (by omega))

end Sub.S6245
