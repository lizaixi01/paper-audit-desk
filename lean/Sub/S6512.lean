import Audit.A4065
import Audit.A4065s5

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S6512

open scoped Classical

private lemma charP_of_card_pow {F : Type} [Field F] [Fintype F] {p m : ℕ}
    (hp : Nat.Prime p) (hm : 0 < m) (hcard : Fintype.card F = p ^ m) :
    CharP F p := by
  have hring : CharP F (ringChar F) := ringChar.charP F
  have hord0 : ((addOrderOf (1 : F) : ℕ) : F) = 0 := by
    rw [← nsmul_one]
    exact addOrderOf_nsmul_eq_zero (1 : F)
  have hdvd1 : ringChar F ∣ addOrderOf (1 : F) :=
    (CharP.cast_eq_zero_iff F (ringChar F) _).mp hord0
  have hdvd : ringChar F ∣ p ^ m := by
    rw [← hcard]
    exact dvd_trans hdvd1 addOrderOf_dvd_card
  have hne0 : ringChar F ≠ 0 := by
    intro h0
    rw [h0] at hdvd
    have hpm : p ^ m = 0 := zero_dvd_iff.mp hdvd
    exact (pow_ne_zero m hp.ne_zero) hpm
  have hprime : Nat.Prime (ringChar F) :=
    (CharP.char_is_prime_or_zero F (ringChar F)).resolve_right hne0
  have heq : ringChar F = p :=
    (Nat.prime_dvd_prime_iff_eq hprime hp).mp (hprime.dvd_of_dvd_pow hdvd)
  rw [← heq]
  exact hring

private lemma add_pow_prime_pow {F : Type} [Field F] {p : ℕ} (hp : Nat.Prime p)
    [CharP F p] (s : ℕ) (x y : F) :
    (x + y) ^ (p ^ s) = x ^ (p ^ s) + y ^ (p ^ s) := by
  haveI : Fact (Nat.Prime p) := ⟨hp⟩
  induction s with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_mul, pow_mul, pow_mul, ih, add_pow_char]

private lemma card_fixed_le {F : Type} [Field F] [Fintype F] {p s : ℕ}
    (hp : Nat.Prime p) (hs : 0 < s) :
    (Finset.univ.filter (fun x : F => x ^ (p ^ s) = x)).card ≤ p ^ s := by
  have hgt1 : 1 < p ^ s := by
    calc 1 < p := hp.one_lt
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ s := Nat.pow_le_pow_right hp.pos hs
  let P : Polynomial F := Polynomial.X ^ (p ^ s) - Polynomial.X
  have hdegX : (Polynomial.X : Polynomial F).natDegree <
      (Polynomial.X ^ (p ^ s) : Polynomial F).natDegree := by
    rw [Polynomial.natDegree_X, Polynomial.natDegree_X_pow]
    exact hgt1
  have hdegP : P.natDegree = p ^ s := by
    dsimp only [P]
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hdegX, Polynomial.natDegree_X_pow]
  have hPne : P ≠ 0 := by
    intro h0
    rw [h0, Polynomial.natDegree_zero] at hdegP
    omega
  have hsub : Finset.univ.filter (fun x : F => x ^ (p ^ s) = x) ⊆ P.roots.toFinset := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hPne, Polynomial.IsRoot.def]
    simp only [P, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, hx, sub_self]
  calc (Finset.univ.filter (fun x : F => x ^ (p ^ s) = x)).card
      ≤ P.roots.toFinset.card := Finset.card_le_card hsub
    _ ≤ P.roots.card := Multiset.toFinset_card_le _
    _ ≤ P.natDegree := Polynomial.card_roots' P
    _ = p ^ s := hdegP

private lemma card_fixed_eq {F : Type} [Field F] [Fintype F] {p s m : ℕ}
    (hp : Nat.Prime p) (hs : 0 < s) (hsm : s ∣ m) (hcard : Fintype.card F = p ^ m) :
    (Finset.univ.filter (fun x : F => x ^ (p ^ s) = x)).card = p ^ s := by
  apply le_antisymm (card_fixed_le hp hs)
  have hps_gt1 : 1 < p ^ s := by
    calc 1 < p := hp.one_lt
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ s := Nat.pow_le_pow_right hp.pos hs
  obtain ⟨q, rfl⟩ := hsm
  have hdvd : p ^ s - 1 ∣ p ^ (s * q) - 1 := by
    have h := Nat.sub_dvd_pow_sub_pow (p ^ s) 1 q
    simpa [pow_mul] using h
  obtain ⟨d, hd⟩ := hdvd
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Fˣ)
  have hord_g : orderOf g = p ^ (s * q) - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card,
      Fintype.card_units, hcard]
  let h : Fˣ := g ^ d
  have hd_pos : 0 < d := by
    by_contra h0
    have hd0 : d = 0 := by omega
    rw [hd0, mul_zero] at hd
    have hge1 : 1 ≤ p ^ (s * q) := Nat.one_le_pow _ _ hp.pos
    have hgt1' : 1 < p ^ (s * q) := by
      have hcard_pos : 0 < Fintype.card Fˣ := Fintype.card_pos
      rw [Fintype.card_units, hcard] at hcard_pos
      omega
    omega
  have hord_h : orderOf h = p ^ s - 1 := by
    dsimp only [h]
    rw [orderOf_pow, hord_g, hd, Nat.gcd_eq_right (dvd_mul_left d _), Nat.mul_div_cancel _ hd_pos]
  let emb : Fin (p ^ s - 1) → F := fun i => ((h ^ (i : ℕ) : Fˣ) : F)
  have hemb_inj : Function.Injective emb := by
    intro i j hij
    have hEq : h ^ (i : ℕ) = h ^ (j : ℕ) := Units.ext hij
    have hlti : (i : ℕ) < orderOf h := by rw [hord_h]; exact i.isLt
    have hltj : (j : ℕ) < orderOf h := by rw [hord_h]; exact j.isLt
    exact Fin.ext (pow_injOn_Iio_orderOf hlti hltj hEq)
  have h0_notMem : (0 : F) ∉ Finset.univ.image emb := by
    simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    intro i hi
    exact Units.ne_zero (h ^ (i : ℕ)) hi
  have hsub : insert (0 : F) (Finset.univ.image emb) ⊆
      Finset.univ.filter (fun x : F => x ^ (p ^ s) = x) := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hx
    rcases hx with rfl | ⟨i, rfl⟩
    · exact zero_pow (by omega)
    · dsimp only [emb]
      have hpow1 : h ^ (p ^ s - 1) = 1 := by
        rw [← hord_h]
        exact pow_orderOf_eq_one h
      have hpowi : (h ^ (i : ℕ)) ^ (p ^ s - 1) = 1 := by
        rw [← pow_mul, mul_comm, pow_mul, hpow1, one_pow]
      have hval1 : (((h ^ (i : ℕ) : Fˣ) : F)) ^ (p ^ s - 1) = 1 := by
        have hv := congrArg Units.val hpowi
        simpa using hv
      have hsplit : p ^ s = (p ^ s - 1) + 1 := by omega
      calc (((h ^ (i : ℕ) : Fˣ) : F)) ^ (p ^ s)
          = (((h ^ (i : ℕ) : Fˣ) : F)) ^ ((p ^ s - 1) + 1) :=
            congrArg (fun k => (((h ^ (i : ℕ) : Fˣ) : F)) ^ k) hsplit
        _ = (((h ^ (i : ℕ) : Fˣ) : F)) ^ (p ^ s - 1) * ((h ^ (i : ℕ) : Fˣ) : F) := pow_succ _ _
        _ = 1 * ((h ^ (i : ℕ) : Fˣ) : F) := by rw [hval1]
        _ = ((h ^ (i : ℕ) : Fˣ) : F) := one_mul _
  have hcard_lhs : (insert (0 : F) (Finset.univ.image emb)).card = p ^ s := by
    rw [Finset.card_insert_of_notMem h0_notMem, Finset.card_image_of_injective _ hemb_inj,
      Finset.card_univ, Fintype.card_fin]
    omega
  calc p ^ s = (insert (0 : F) (Finset.univ.image emb)).card := hcard_lhs.symm
    _ ≤ (Finset.univ.filter (fun x : F => x ^ (p ^ s) = x)).card := Finset.card_le_card hsub

private lemma fixedSubfield_exists {F : Type} [Field F] [Fintype F] {p s m : ℕ}
    (hp : Nat.Prime p) (hodd : Odd p) (hs : 0 < s) (hm : 0 < m) (hsm : s ∣ m)
    (hcard : Fintype.card F = p ^ m) :
    ∃ K : Subfield F, Nat.card K = p ^ s ∧ ∀ x : F, x ∈ K ↔ x ^ (p ^ s) = x := by
  haveI : CharP F p := charP_of_card_pow hp hm hcard
  have hodd_pow : Odd (p ^ s) := hodd.pow
  let K : Subfield F :=
    { carrier := { x : F | x ^ (p ^ s) = x }
      mul_mem' := fun {a b} ha hb => by
        change (a * b) ^ (p ^ s) = a * b
        rw [mul_pow, ha, hb]
      one_mem' := one_pow _
      add_mem' := fun {a b} ha hb => by
        change (a + b) ^ (p ^ s) = a + b
        rw [add_pow_prime_pow hp s a b, ha, hb]
      zero_mem' := zero_pow (pow_ne_zero s hp.ne_zero)
      neg_mem' := fun {a} ha => by
        change (-a) ^ (p ^ s) = -a
        rw [hodd_pow.neg_pow, ha]
      inv_mem' := fun {a} ha => by
        change (a⁻¹) ^ (p ^ s) = a⁻¹
        rw [inv_pow, ha] }
  refine ⟨K, ?_, fun _ => Iff.rfl⟩
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  exact card_fixed_eq hp hs hsm hcard

private lemma subfield_mem_iff_pow_eq {F : Type} [Field F] [Fintype F] {p s : ℕ}
    (hp : Nat.Prime p) (hs : 0 < s) (K : Subfield F) (hK : Nat.card K = p ^ s) :
    ∀ x : F, x ∈ K ↔ x ^ (p ^ s) = x := by
  have hKcard : Fintype.card K = p ^ s := by
    rwa [← Nat.card_eq_fintype_card]
  have hfwd : ∀ x : F, x ∈ K → x ^ (p ^ s) = x := by
    intro x hx
    have hpow : (⟨x, hx⟩ : K) ^ (Fintype.card K) = ⟨x, hx⟩ := FiniteField.pow_card (⟨x, hx⟩ : K)
    rw [hKcard] at hpow
    exact congrArg Subtype.val hpow
  let SK : Finset F := Finset.univ.filter (fun x : F => x ∈ K)
  let SF : Finset F := Finset.univ.filter (fun x : F => x ^ (p ^ s) = x)
  have hsub : SK ⊆ SF := by
    intro x hx
    simp only [SK, SF, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact hfwd x hx
  have hSKcard : SK.card = p ^ s := by
    dsimp only [SK]
    rw [← Fintype.card_subtype, hKcard]
  have hSFle : SF.card ≤ p ^ s := card_fixed_le hp hs
  have hEq : SK = SF := Finset.eq_of_subset_of_card_le hsub (by omega)
  intro x
  have hmem : x ∈ SK ↔ x ∈ SF := by rw [hEq]
  simpa [SK, SF] using hmem

private lemma tgrsCode_carrier_eq {F : Type} [Field F] {k n : ℕ}
    (α v : Fin n → F) (t h : ℕ) (η : F) :
    (Audit.A4065.tgrsCode k α v t h η : Set (Fin n → F)) =
      Audit.A4065s5.tgrsCode (k := k) α v t h η := by
  ext c
  simp only [SetLike.mem_coe, Audit.A4065.tgrsCode, LinearMap.mem_range, Matrix.mulVecLin_apply,
    Audit.A4065s5.tgrsCode, Set.mem_setOf_eq]
  constructor
  · rintro ⟨a, rfl⟩
    refine ⟨a, fun i => ?_⟩
    simp only [Matrix.mulVec, dotProduct, Audit.A4065.tgrsGen, Audit.A4065s5.evalTwisted]
    have hsplit : (∑ j : Fin k, v i *
        (α i ^ (j : ℕ) + if (j : ℕ) = h then η * α i ^ (k - 1 + t) else 0) * a j) =
        (∑ j : Fin k, v i * (a j * α i ^ (j : ℕ))) +
        (∑ j : Fin k, if (j : ℕ) = h then v i * (η * a j * α i ^ (k - 1 + t)) else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> ring
    rw [hsplit, mul_add, Finset.mul_sum]
    congr 1
    by_cases hh : h < k
    · rw [dif_pos hh]
      have huniq : (∑ j : Fin k, if (j : ℕ) = h then v i * (η * a j * α i ^ (k - 1 + t)) else 0) =
          v i * (η * a ⟨h, hh⟩ * α i ^ (k - 1 + t)) := by
        rw [Finset.sum_eq_single ⟨h, hh⟩]
        · simp
        · intro j _ hj
          have hne : (j : ℕ) ≠ h := fun hEq => hj (Fin.ext hEq)
          simp [hne]
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
      exact huniq
    · rw [dif_neg hh, mul_zero]
      refine Finset.sum_eq_zero fun j _ => ?_
      have hne : (j : ℕ) ≠ h := fun hEq => hh (hEq ▸ j.isLt)
      simp [hne]
  · rintro ⟨a, ha⟩
    refine ⟨a, ?_⟩
    ext i
    rw [ha i]
    simp only [Matrix.mulVec, dotProduct, Audit.A4065.tgrsGen, Audit.A4065s5.evalTwisted]
    have hsplit : (∑ j : Fin k, v i *
        (α i ^ (j : ℕ) + if (j : ℕ) = h then η * α i ^ (k - 1 + t) else 0) * a j) =
        (∑ j : Fin k, v i * (a j * α i ^ (j : ℕ))) +
        (∑ j : Fin k, if (j : ℕ) = h then v i * (η * a j * α i ^ (k - 1 + t)) else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> ring
    rw [hsplit, mul_add, Finset.mul_sum]
    congr 1
    by_cases hh : h < k
    · rw [dif_pos hh]
      rw [Finset.sum_eq_single ⟨h, hh⟩]
      · simp
      · intro j _ hj
        have hne : (j : ℕ) ≠ h := fun hEq => hj (Fin.ext hEq)
        simp [hne]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    · rw [dif_neg hh, mul_zero]
      refine Finset.sum_eq_zero fun j _ => ?_
      have hne : (j : ℕ) ≠ h := fun hEq => hh (hEq ▸ j.isLt)
      simp [hne]

private lemma selfDual_iff {F : Type} [Field F] {n : ℕ} (C : Submodule F (Fin n → F)) :
    C = Audit.A4065.dualCode C ↔ Audit.A4065s5.IsSelfDual (C : Set (Fin n → F)) := by
  rw [SetLike.ext'_iff]
  rfl

theorem solution : Audit.A4065.claim_5 ↔ Audit.A4065s5.claim_1 := by
  constructor
  · intro h p t s m hp hodd ht hs hm h2sm F _ _ hcard β hβ0 hβpow α hα_inj hα_range v hv
    have h2m : 2 ∣ m := dvd_trans (dvd_mul_right 2 s) h2sm
    have hsm2 : s ∣ m / 2 := by
      obtain ⟨q, hq⟩ := h2sm
      refine ⟨q, ?_⟩
      rw [hq, mul_assoc, Nat.mul_div_cancel_left _ (by norm_num : 0 < 2)]
    have hsm : s ∣ m := dvd_trans (dvd_mul_left s 2) h2sm
    obtain ⟨K, hKcard, hKmem⟩ := fixedSubfield_exists hp hodd hs hm hsm hcard
    have hβK : β ∉ K := by
      rw [hKmem]
      exact hβpow
    have hα_range' : Set.range α = { x : F | ∃ a ∈ K, a ≠ 0 ∧ x = β + a } := by
      rw [hα_range]
      ext x
      simp only [Set.mem_setOf_eq, hKmem]
      constructor
      · rintro ⟨a, ha0, hapow, rfl⟩; exact ⟨a, hapow, ha0, rfl⟩
      · rintro ⟨a, hapow, ha0, rfl⟩; exact ⟨a, ha0, hapow, rfl⟩
    have hsd := h p t s m hp hodd ht hs hm h2m hsm2 F hcard K hKcard β hβ0 hβK
      (-(2 : F) * β⁻¹) rfl α hα_inj hα_range' v hv
    rw [selfDual_iff, tgrsCode_carrier_eq] at hsd
    exact hsd
  · intro h p t s m hp hodd ht hs hm h2m hsm2 F _ _ hcard K hKcard β hβ0 hβK η hη
      α hα_inj hα_range v hv
    have h2sm : 2 * s ∣ m := by
      obtain ⟨q, hq⟩ := hsm2
      refine ⟨q, ?_⟩
      have h2 : 2 * (m / 2) = m := Nat.mul_div_cancel' h2m
      rw [← h2, hq, mul_assoc]
    have hKmem := subfield_mem_iff_pow_eq hp hs K hKcard
    have hβpow : β ^ (p ^ s) ≠ β := fun hEq => hβK ((hKmem β).mpr hEq)
    have hα_range' : Set.range α = { x : F | ∃ a : F, a ≠ 0 ∧ a ^ (p ^ s) = a ∧ x = β + a } := by
      rw [hα_range]
      ext x
      simp only [Set.mem_setOf_eq, hKmem]
      constructor
      · rintro ⟨a, hapow, ha0, rfl⟩; exact ⟨a, ha0, hapow, rfl⟩
      · rintro ⟨a, ha0, hapow, rfl⟩; exact ⟨a, hapow, ha0, rfl⟩
    subst hη
    have hsd := h p t s m hp hodd ht hs hm h2sm F hcard β hβ0 hβpow α hα_inj hα_range' v hv
    rw [selfDual_iff, tgrsCode_carrier_eq]
    exact hsd

end Sub.S6512
