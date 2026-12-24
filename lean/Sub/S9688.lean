import Mathlib
import Audit.A9233

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9688

lemma aux9233_dvd {k m C : ℕ} (hk : 0 < k) (hm : 0 < m)
    (hC : Even C ∨ padicValNat 2 k < padicValNat 2 m) :
    Nat.gcd k m ∣ C * (m * (m - 1) / 2) := by
  by_cases hodd : Odd m
  · obtain ⟨m1, rfl⟩ := hodd
    have hdiv : (2 * m1 + 1) * (2 * m1 + 1 - 1) / 2 = (2 * m1 + 1) * m1 := by
      have h : (2 * m1 + 1) * (2 * m1 + 1 - 1) =
          2 * ((2 * m1 + 1) * m1) := by
        rw [show 2 * m1 + 1 - 1 = 2 * m1 from by omega]
        ring
      rw [h]
      exact Nat.mul_div_cancel_left _ (by norm_num)
    rw [hdiv]
    have hdvd : Nat.gcd k (2 * m1 + 1) ∣ 2 * m1 + 1 :=
      Nat.gcd_dvd_right k _
    refine dvd_trans hdvd ?_
    use C * m1
    ring
  · have heven : Even m := Nat.not_odd_iff_even.mp hodd
    obtain ⟨m1, hm1⟩ := heven
    have hm2 : m = 2 * m1 := by omega
    subst hm2
    have hm1pos : 0 < m1 := by omega
    have hdiv : 2 * m1 * (2 * m1 - 1) / 2 = m1 * (2 * m1 - 1) := by
      have h : 2 * m1 * (2 * m1 - 1) = 2 * (m1 * (2 * m1 - 1)) := by
        obtain ⟨m2, rfl⟩ := Nat.exists_eq_succ_of_ne_zero
          (show m1 ≠ 0 by omega)
        rw [show 2 * (m2 + 1) - 1 = 2 * m2 + 1 from by omega]
        ring
      rw [h]
      exact Nat.mul_div_cancel_left _ (by norm_num)
    rw [hdiv]
    rcases hC with hCeven | hpadic
    · obtain ⟨C1, hC1⟩ := hCeven
      have hC2 : C = 2 * C1 := by omega
      subst hC2
      have hdvd : Nat.gcd k (2 * m1) ∣ 2 * m1 := Nat.gcd_dvd_right k _
      refine dvd_trans hdvd ?_
      use C1 * (2 * m1 - 1)
      ring
    · have hdvd : Nat.gcd k (2 * m1) ∣ m1 := by
        have hk0 : k ≠ 0 := by omega
        have hm10 : m1 ≠ 0 := by omega
        have hd0 : Nat.gcd k (2 * m1) ≠ 0 := by
          simp [Nat.gcd_eq_zero_iff, hk0]
        apply (Nat.factorization_le_iff_dvd hd0 hm10).mp
        rw [Finsupp.le_iff]
        intro p _
        have hfact_gcd : (Nat.gcd k (2 * m1)).factorization p =
            min (k.factorization p) ((2 * m1).factorization p) := by
          rw [Nat.factorization_gcd hk0 (by positivity)]
          simp [Finsupp.inf_apply]
        have hfact_2m1 : (2 * m1).factorization p =
            (if p = 2 then 1 else 0) + m1.factorization p := by
          rw [Nat.factorization_mul (by norm_num) hm10,
            Nat.Prime.factorization Nat.prime_two]
          simp only [Finsupp.add_apply, Finsupp.single_apply]
          by_cases hp : p = 2
          · simp [hp]
          · rw [if_neg (fun h : 2 = p => hp h.symm), if_neg hp]
        rw [hfact_gcd, hfact_2m1]
        by_cases hp : p = 2
        · subst hp
          rw [if_pos rfl]
          have h1 : padicValNat 2 k = k.factorization 2 := by
            calc padicValNat 2 k = multiplicity 2 k := by exact?
              _ = k.factorization 2 :=
                Nat.multiplicity_eq_factorization Nat.prime_two
          have h2 : padicValNat 2 (2 * m1) = (2 * m1).factorization 2 := by
            calc padicValNat 2 (2 * m1) = multiplicity 2 (2 * m1) := by
                  exact?
              _ = (2 * m1).factorization 2 :=
                Nat.multiplicity_eq_factorization Nat.prime_two
          rw [hfact_2m1, if_pos rfl] at h2
          omega
        · rw [if_neg hp, zero_add]
          exact min_le_right _ _
      refine dvd_trans hdvd ?_
      use C * (2 * m1 - 1)
      ring

lemma aux9233_solve {k m C : ℕ} (hk : 0 < k) (hm : 0 < m)
    (hC : Even C ∨ padicValNat 2 k < padicValNat 2 m) :
    ∃ y : ZMod m, k • y = ((C * (m * (m - 1) / 2) : ℕ) : ZMod m) := by
  obtain ⟨R1, hR⟩ := aux9233_dvd hk hm hC
  refine ⟨((Nat.gcdA k m * (R1 : ℤ) : ℤ) : ZMod m), ?_⟩
  have hbez : (k : ℤ) * Nat.gcdA k m =
      (Nat.gcd k m : ℤ) - Nat.gcdB k m * (m : ℤ) := by
    have h := Nat.gcd_eq_gcd_ab k m
    linarith
  have hcast : ((k : ℤ) * (Nat.gcdA k m * (R1 : ℤ)) : ZMod m) =
      (((Nat.gcd k m : ℤ) * (R1 : ℤ)) : ZMod m) := by
    have h1 : (k : ℤ) * (Nat.gcdA k m * (R1 : ℤ)) =
        (Nat.gcd k m : ℤ) * (R1 : ℤ) -
          (Nat.gcdB k m * (R1 : ℤ)) * (m : ℤ) := by
      linear_combination (R1 : ℤ) * hbez
    have h2 := congrArg (fun z : ℤ => (z : ZMod m)) h1
    push_cast at h2
    simpa [ZMod.natCast_self] using h2
  rw [nsmul_eq_mul]
  have h2 : (k : ZMod m) * ((Nat.gcdA k m * (R1 : ℤ) : ℤ) : ZMod m) =
      ((k : ℤ) * (Nat.gcdA k m * (R1 : ℤ)) : ZMod m) := by
    push_cast
    ring
  rw [h2, hcast]
  have h3 : (((Nat.gcd k m : ℤ) * (R1 : ℤ)) : ZMod m) =
      ((Nat.gcd k m * R1 : ℕ) : ZMod m) := by
    push_cast
    ring
  rw [h3, ← hR]

lemma aux9233_sum_coord {r : ℕ} (n : Fin r → ℕ) [∀ j, NeZero (n j)]
    (i : Fin r) :
    ∑ x : (∀ j : Fin r, ZMod (n j)), x i =
      (Fintype.card (∀ j : {j : Fin r // j ≠ i}, ZMod (n j.val))) •
        ∑ t : ZMod (n i), t := by
  have h1 : ∑ x : (∀ j : Fin r, ZMod (n j)), x i =
      ∑ y : ZMod (n i) × (∀ j : {j : Fin r // j ≠ i}, ZMod (n j.val)),
        y.1 :=
    (Equiv.piSplitAt i (fun j => ZMod (n j))).sum_comp (fun y => y.1)
  rw [h1, Fintype.sum_prod_type, nsmul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

lemma aux9233_sum_zmod {m : ℕ} [NeZero m] (hm : 0 < m) :
    ∑ t : ZMod m, t = ((m * (m - 1) / 2 : ℕ) : ZMod m) := by
  haveI : NeZero m := ⟨by omega⟩
  have h1 : ∑ t : ZMod m, t = ∑ t ∈ Finset.range m, (t : ZMod m) := by
    apply Finset.sum_bij (fun t _ => t.val)
    · intro t _
      rw [Finset.mem_range]
      exact ZMod.val_lt t
    · intro t₁ _ t₂ _ h
      exact ZMod.val_injective m h
    · intro t ht
      rw [Finset.mem_range] at ht
      exact ⟨(t : ZMod m), Finset.mem_univ _,
        ZMod.val_natCast_of_lt ht⟩
    · intro t _
      exact (ZMod.natCast_zmod_val t).symm
  rw [h1, ← Nat.cast_sum]
  congr 1
  exact Finset.sum_range_id m

theorem prove_claim_1 : Audit.A9233.claim_1 := by
  intro G _ _ _ r n hr hn hG k hk0 hkcard last hlast hpadic
  obtain ⟨e⟩ := hG
  haveI : ∀ j, NeZero (n j) := fun j => ⟨by have h := hn j; omega⟩
  have hex : ∀ i : Fin r, ∃ y : ZMod (n i),
      k • y = ∑ x : (∀ j : Fin r, ZMod (n j)), x i := by
    intro i
    rw [aux9233_sum_coord, aux9233_sum_zmod (hn i)]
    have hC : Even (Fintype.card
          (∀ j : {j : Fin r // j ≠ i}, ZMod (n j.val))) ∨
        padicValNat 2 k < padicValNat 2 (n i) := by
      by_cases hi : i = last
      · right
        rw [hi]
        exact hpadic
      · left
        by_contra hnot
        have hdvd : n last ∣ Fintype.card
            (∀ j : {j : Fin r // j ≠ i}, ZMod (n j.val)) := by
          rw [Fintype.card_pi]
          have hmem : (⟨last, fun h => hi h.symm⟩ :
              {j : Fin r // j ≠ i}) ∈ Finset.univ := Finset.mem_univ _
          refine dvd_trans ?_ (Finset.dvd_prod_of_mem
            (fun j : {j : Fin r // j ≠ i} =>
              Fintype.card (ZMod (n j.val))) hmem)
          simp
        have hnoteven : ¬ Even (n last) := by
          intro hev
          apply hnot
          obtain ⟨q, hq⟩ := hdvd
          rw [hq]
          exact hev.mul_right q
        have h1 : 1 ≤ padicValNat 2 (n last) := by omega
        rw [Nat.padicValNat_def] at h1
        have hdvd2 : 2 ∣ n last := by
          have h := (Nat.pow_dvd_iff_le_padicValNat (p := 2) (n := n last)
            (k := 1) (by norm_num)
            (by have hpos := hn last; omega)).mpr h1
          simpa using h
        obtain ⟨q, hq⟩ := hdvd2
        exact hnoteven ⟨q, by omega⟩
    obtain ⟨y, hy⟩ := aux9233_solve hk0 (hn i) hC
    refine ⟨y, ?_⟩
    rw [hy]
    simp only [nsmul_eq_mul, Nat.cast_mul]
  choose b hb using hex
  set a := e.symm b with hadef
  have hka : k • a = ∑ g : G, g := by
    apply e.injective
    rw [map_nsmul]
    have hea : e a = b := by simp [hadef]
    have hsum_e : e (∑ g : G, g) = ∑ g : G, e g :=
      map_sum e (fun g : G => g) Finset.univ
    rw [hea, hsum_e]
    funext i
    rw [Pi.smul_apply, hb i, Finset.sum_apply]
    exact (Equiv.sum_comp e.toEquiv
      (fun x : (∀ j : Fin r, ZMod (n j)) => x i)).symm
  have hN : 1 ≤ Fintype.card G := Fintype.card_pos
  unfold Audit.A9233.zeroSumSubsetCount
  apply Nat.card_congr
  have hinj_add : Function.Injective (fun x : G => x + a) := by
    intro x y h
    change x + a = y + a at h
    exact add_right_cancel h
  have hinj_sub : Function.Injective (fun x : G => x - a) := by
    intro x y h
    change x - a = y - a at h
    have h2 : x - a + a = y - a + a := by rw [h]
    simpa using h2
  refine Equiv.mk (fun S => ⟨Finset.univ \ S.1.image (fun x : G => x + a),
      ?_, ?_⟩)
    (fun U => ⟨(Finset.univ \ U.1).image (fun x : G => x - a), ?_, ?_⟩)
    ?_ ?_
  · rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Finset.card_image_of_injective _ hinj_add, S.2.1]
  · rw [Finset.sum_sdiff_eq_sub (Finset.subset_univ _)]
    have himage : ∑ x ∈ S.1.image (fun x : G => x + a), x = k • a := by
      rw [Finset.sum_image (fun x _ y _ h => hinj_add h),
        Finset.sum_add_distrib, S.2.2, Finset.sum_const, S.2.1]
      simp
    rw [himage, ← hka, sub_self]
  · rw [Finset.card_image_of_injective _ hinj_sub,
      Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, U.2.1]
    omega
  · have himage : ∑ x ∈ (Finset.univ \ U.1).image (fun x : G => x - a), x =
        (∑ x ∈ Finset.univ \ U.1, x) - k • a := by
      rw [Finset.sum_image (fun x _ y _ h => hinj_sub h),
        Finset.sum_sub_distrib, Finset.sum_const]
      have hcard : (Finset.univ \ U.1).card = k := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
          U.2.1]
        omega
      rw [hcard]
    rw [himage, Finset.sum_sdiff_eq_sub (Finset.subset_univ _), U.2.2,
      sub_zero, ← hka, sub_self]
  · intro S
    apply Subtype.ext
    show ((Finset.univ \ (Finset.univ \
        S.1.image (fun x : G => x + a))).image (fun x : G => x - a)) = S.1
    have hcompl : Finset.univ \ (Finset.univ \
        S.1.image (fun x : G => x + a)) =
        S.1.image (fun x : G => x + a) := by
      ext x
      simp
    rw [hcompl, Finset.image_image]
    have hcomp : (fun x : G => x - a) ∘ (fun x : G => x + a) = id := by
      funext x
      simp
    rw [hcomp, Finset.image_id]
  · intro U
    apply Subtype.ext
    show Finset.univ \ (((Finset.univ \ U.1).image
        (fun x : G => x - a)).image (fun x : G => x + a)) = U.1
    rw [Finset.image_image]
    have hcomp : (fun x : G => x + a) ∘ (fun x : G => x - a) = id := by
      funext x
      simp
    rw [hcomp, Finset.image_id]
    ext x
    simp

end Sub.S9688
