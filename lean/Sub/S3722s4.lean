import Mathlib
import Audit.A3722
import Audit.A3722s4

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3722s4

private lemma exists_lt_pow_mod_eq {q n : ℕ} (hq : Nat.Coprime q n) (hn : 0 < n) (x k : ℕ) :
    ∃ r < n, (x * q ^ r) % n = (x * q ^ k) % n := by
  have : NeZero n := ⟨hn.ne'⟩
  let u : (ZMod n)ˣ := ZMod.unitOfCoprime q hq
  have hord_pos : 0 < orderOf u := orderOf_pos u
  have hord_le : orderOf u ≤ n := by
    calc orderOf u ≤ Fintype.card (ZMod n)ˣ := orderOf_le_card_univ
      _ ≤ Fintype.card (ZMod n) := Fintype.card_le_of_injective Units.val Units.val_injective
      _ = n := ZMod.card n
  refine ⟨k % orderOf u, lt_of_lt_of_le (Nat.mod_lt k hord_pos) hord_le, ?_⟩
  have hpow : (u : ZMod n) ^ (k % orderOf u) = (u : ZMod n) ^ k :=
    congrArg Units.val (pow_mod_orderOf u k)
  have hval : ((x * q ^ (k % orderOf u) : ℕ) : ZMod n) = ((x * q ^ k : ℕ) : ZMod n) := by
    push_cast
    simpa [u, ZMod.coe_unitOfCoprime] using congrArg ((x : ZMod n) * ·) hpow
  exact (ZMod.natCast_eq_natCast_iff' _ _ n).1 hval

private lemma inDefiningSet_iff {q n b D : ℕ} (hq : Nat.Coprime q n) (hn : 0 < n) (hD : 2 ≤ D) (i : Fin n) :
    Audit.A3722s4.inDefiningSet q n b D i ↔ (i : ℕ) ∈ Audit.A3722.bchDefiningSet q n D b := by
  simp only [Audit.A3722s4.inDefiningSet, Audit.A3722.bchDefiningSet, Audit.A3722.cycCoset,
    Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_range, Finset.mem_image]
  constructor
  · rintro ⟨r, ⟨hlo, hhi⟩, k, hk⟩
    obtain ⟨t, ht, heq⟩ := exists_lt_pow_mod_eq hq hn r k
    refine ⟨r - b, by omega, t, ht, ?_⟩
    have hrb : b + (r - b) = r := by omega
    rw [hrb, heq, ← hk, Nat.mod_eq_of_lt i.isLt]
  · rintro ⟨j, hj, k, _, hk⟩
    refine ⟨b + j, ⟨by omega, by omega⟩, k, ?_⟩
    rw [Nat.mod_eq_of_lt i.isLt, hk]

private lemma isPrimNthRoot_iff {E : Type*} [Field E] {ξ : E} {n : ℕ} (hn : 0 < n) :
    Audit.A3722s4.IsPrimNthRoot ξ n ↔ IsPrimitiveRoot ξ n := by
  constructor
  · rintro ⟨hpow, hmin⟩
    refine IsPrimitiveRoot.iff_def ξ n |>.2 ⟨hpow, fun l hl => ?_⟩
    by_contra hndvd
    have hne : l % n ≠ 0 := fun h => hndvd (Nat.dvd_of_mod_eq_zero h)
    have hlt : l % n < n := Nat.mod_lt l hn
    have hpos : 0 < l % n := Nat.pos_of_ne_zero hne
    have hmod : ξ ^ (l % n) = 1 := by
      have hdiv := Nat.div_add_mod l n
      have : ξ ^ l = (ξ ^ n) ^ (l / n) * ξ ^ (l % n) := by
        rw [← pow_mul, ← pow_add, hdiv]
      rw [hl, hpow, one_pow, one_mul] at this
      exact this.symm
    exact hmin (l % n) hpos hlt hmod
  · intro h
    exact ⟨h.pow_eq_one, fun k hk hlt => h.pow_ne_one_of_pos_of_lt hk.ne' hlt⟩

private lemma isPrimitiveRoot_map {E₁ E₂ : Type*} [Field E₁] [Field E₂]
    (φ : E₁ →+* E₂) {ξ : E₁} {n : ℕ} (hn : 0 < n) :
    IsPrimitiveRoot (φ ξ) n ↔ IsPrimitiveRoot ξ n := by
  rw [← isPrimNthRoot_iff hn, ← isPrimNthRoot_iff hn]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨φ.injective (by simpa [map_pow, map_one] using h1),
      fun k hk hlt heq => h2 k hk hlt (by simpa [map_pow, map_one] using congrArg φ heq)⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by simpa [map_pow, map_one] using congrArg φ h1,
      fun k hk hlt heq => h2 k hk hlt (φ.injective (by simpa [map_pow, map_one] using heq))⟩

private lemma bchCode_eq_of_algHom {F K₁ K₂ : Type*} [Field F] [Field K₁] [Field K₂]
    [Algebra F K₁] [Algebra F K₂] (φ : K₁ →ₐ[F] K₂) (ξ : K₁) (q n D b : ℕ) :
    Audit.A3722.bchCode F ξ q n D b = Audit.A3722.bchCode F (φ ξ) q n D b := by
  ext c
  change (∀ i ∈ Audit.A3722.bchDefiningSet q n D b,
      ∑ j : Fin n, algebraMap F K₁ (c j) * (ξ ^ i) ^ (j : ℕ) = 0) ↔
    (∀ i ∈ Audit.A3722.bchDefiningSet q n D b,
      ∑ j : Fin n, algebraMap F K₂ (c j) * ((φ ξ) ^ i) ^ (j : ℕ) = 0)
  refine forall₂_congr fun i _ => ?_
  have heq : φ (∑ j : Fin n, algebraMap F K₁ (c j) * (ξ ^ i) ^ (j : ℕ)) =
      ∑ j : Fin n, algebraMap F K₂ (c j) * ((φ ξ) ^ i) ^ (j : ℕ) := by
    simp [map_sum, map_mul, map_pow, AlgHom.commutes]
  rw [← heq, map_eq_zero_iff φ φ.injective]

private lemma bchCode_s4_eq {F : Type*} [Field F] (ξ : AlgebraicClosure F)
    {q n D b : ℕ} (hq : Nat.Coprime q n) (hn : 0 < n) (hD : 2 ≤ D) (_hξ : ξ ^ n = 1) :
    Audit.A3722s4.bchCode F n q b D ξ = Audit.A3722.bchCode F ξ q n D b := by
  unfold Audit.A3722s4.bchCode
  have hset : {v : Fin n → F | ∀ i : Fin n, Audit.A3722s4.inDefiningSet q n b D i →
      ∑ j : Fin n, algebraMap F (AlgebraicClosure F) (v j) * ξ ^ ((i : ℕ) * (j : ℕ)) = 0} =
      (Audit.A3722.bchCode F ξ q n D b : Set (Fin n → F)) := by
    ext v
    change (∀ i : Fin n, Audit.A3722s4.inDefiningSet q n b D i →
        ∑ j : Fin n, algebraMap F (AlgebraicClosure F) (v j) * ξ ^ ((i : ℕ) * (j : ℕ)) = 0) ↔
      (∀ i ∈ Audit.A3722.bchDefiningSet q n D b,
        ∑ j : Fin n, algebraMap F (AlgebraicClosure F) (v j) * (ξ ^ i) ^ (j : ℕ) = 0)
    constructor
    · intro hv i hi
      have hlt : i < n := by
        simp only [Audit.A3722.bchDefiningSet, Audit.A3722.cycCoset,
          Finset.mem_biUnion, Finset.mem_range, Finset.mem_image] at hi
        obtain ⟨_, _, _, _, rfl⟩ := hi
        exact Nat.mod_lt _ hn
      have h1 := hv ⟨i, hlt⟩ ((inDefiningSet_iff hq hn hD ⟨i, hlt⟩).2 hi)
      simpa [pow_mul] using h1
    · intro hv i hi
      have h1 := hv i.1 ((inDefiningSet_iff hq hn hD i).1 hi)
      simpa [pow_mul] using h1
  rw [hset, Submodule.span_coe_eq_restrictScalars, Submodule.restrictScalars_self]

private lemma minDistGe_iff_minDistAtLeast {F : Type*} [Field F] [DecidableEq F] {n : ℕ}
    (C : Submodule F (Fin n → F)) (d : ℕ) :
    Audit.A3722.minDistGe C d ↔ Audit.A3722s4.minDistAtLeast F C d := by
  have hw : ∀ v : Fin n → F, hammingDist v 0 = Audit.A3722s4.hammingWeight v := by
    intro v
    unfold hammingDist Audit.A3722s4.hammingWeight
    congr 1; ext i; simp
  constructor
  · intro h v hv hne
    rw [← hw v]
    exact h v hv 0 C.zero_mem hne
  · intro h x hx y hy hne
    have hsub : x - y ∈ C := C.sub_mem hx hy
    have hne' : x - y ≠ 0 := sub_ne_zero.2 hne
    have hd : hammingDist x y = Audit.A3722s4.hammingWeight (x - y) := by
      unfold hammingDist Audit.A3722s4.hammingWeight
      congr 1; ext i; simp [sub_eq_zero]
    rw [hd]
    exact h (x - y) hsub hne'

private lemma sub_div_le_mul {q M δ : ℕ} (hq : 1 ≤ q) (hδ : δ ≤ q * M) :
    δ - δ / q ≤ (q - 1) * M := by
  have hdiv : q * (δ / q) + δ % q = δ := Nat.div_add_mod δ q
  have hlt : δ % q < q := Nat.mod_lt δ (by omega)
  have hdq : δ / q ≤ δ := Nat.div_le_self δ q
  have hq0 : (q : ℤ) ≠ 0 := by omega
  have hrem0 : 0 ≤ (δ : ℤ) % (q : ℤ) := Int.emod_nonneg _ hq0
  have hleM : δ / q ≤ M := by
    by_contra h; push Not at h
    have : q * (M + 1) ≤ q * (δ / q) := Nat.mul_le_mul_left q h
    rw [Nat.mul_add, Nat.mul_one] at this
    nlinarith
  zify [hq, hdq] at hdiv hlt hδ hleM ⊢
  nlinarith

private lemma param_bound_le {q m δ : ℕ} (hq : 2 ≤ q) (hm4 : 4 ≤ m) (hme : Even m)
    (hδ : δ ≤ q ^ ((m - 1) / 2 + 1)) :
    2 * m * (δ - δ / q) ≤ q ^ m := by
  obtain ⟨k, rfl⟩ := hme
  have hk2 : 2 ≤ k := by omega
  have hfl : (k + k - 1) / 2 + 1 = k := by omega
  rw [hfl] at hδ
  have hpow : q ^ k = q * q ^ (k - 1) := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
  have hsd : δ - δ / q ≤ (q - 1) * q ^ (k - 1) := sub_div_le_mul (by omega) (hpow ▸ hδ)
  have hkey : ∀ t, 2 ≤ t → 4 * t * (q - 1) ≤ q ^ (t + 1) := by
    intro t ht2
    induction t, ht2 using Nat.le_induction with
    | base =>
      zify [show 1 ≤ q by omega]
      have hq2 : (2 : ℤ) ≤ (q : ℤ) := by exact_mod_cast hq
      have hpoly : (q : ℤ) ^ 3 - 8 * ((q : ℤ) - 1) = ((q : ℤ) - 2) * ((q : ℤ) ^ 2 + 2 * (q : ℤ) - 4) := by ring
      have hfac : 0 ≤ (q : ℤ) ^ 2 + 2 * (q : ℤ) - 4 := by nlinarith
      have hdiff : 0 ≤ (q : ℤ) ^ 3 - 8 * ((q : ℤ) - 1) := by rw [hpoly]; exact mul_nonneg (by linarith) hfac
      norm_num at hdiff ⊢
      linarith
    | succ t ht ih =>
      have h1 : 4 * (t + 1) * (q - 1) ≤ 2 * (4 * t * (q - 1)) := by
        zify [show 1 ≤ q by omega]
        have : (2 : ℤ) ≤ (q : ℤ) := by exact_mod_cast hq
        have : (2 : ℤ) ≤ (t : ℤ) := by exact_mod_cast ht
        nlinarith
      have h2 : 2 * q ^ (t + 1) ≤ q ^ (t + 2) := by
        calc 2 * q ^ (t + 1) ≤ q * q ^ (t + 1) := Nat.mul_le_mul_right _ hq
          _ = q ^ (t + 2) := by rw [← pow_succ']
      calc 4 * (t + 1) * (q - 1) ≤ 2 * (4 * t * (q - 1)) := h1
        _ ≤ 2 * q ^ (t + 1) := Nat.mul_le_mul_left 2 ih
        _ ≤ q ^ (t + 2) := h2
  have hkey_k := hkey k hk2
  calc 2 * (k + k) * (δ - δ / q)
      = 4 * k * (δ - δ / q) := by ring
    _ ≤ 4 * k * ((q - 1) * q ^ (k - 1)) := Nat.mul_le_mul_left _ hsd
    _ = 4 * k * (q - 1) * q ^ (k - 1) := by ring
    _ ≤ q ^ (k + 1) * q ^ (k - 1) := Nat.mul_le_mul_right _ hkey_k
    _ = q ^ (k + k) := by rw [← pow_add, show k + 1 + (k - 1) = k + k by omega]

private lemma primePowerNat_of_fintype_field (F : Type) [Field F] [Fintype F] :
    Audit.A3722s4.PrimePowerNat (Fintype.card F) := by
  obtain ⟨p, hchar⟩ := CharP.exists F
  have hp : p.Prime := (CharP.char_is_prime_or_zero F p).resolve_right
    (CharP.char_ne_zero_of_finite F p)
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨n, _, hcard⟩ := FiniteField.card F p
  exact ⟨p, n, hp, n.pos, hcard⟩

theorem solution : Audit.A3722.claim_4 ↔ Audit.A3722s4.claim_1 := by
  constructor
  · intro h F _ _ q m δ hcard _ _ hδ2 hδhi hme hm4
    dsimp only
    intro _ ξ hξ
    let n := q ^ m + 1
    have hn_pos : 0 < n := Nat.succ_pos _
    have hq_ge2 : 2 ≤ q := by rw [← hcard]; exact Fintype.one_lt_card
    have hcop : Nat.Coprime q n := by
      have hm_pos : 0 < m := by omega
      have h1 : Nat.Coprime (1 + q * q ^ (m - 1)) q := by simp
      have h2 : q * q ^ (m - 1) = q ^ m := by rw [← pow_succ', show m - 1 + 1 = m by omega]
      rw [h2, add_comm] at h1
      exact h1.symm
    have hξp : IsPrimitiveRoot ξ n := (isPrimNthRoot_iff hn_pos).1 hξ
    have halg : IsAlgebraic F ξ := by
      refine ⟨Polynomial.X ^ n - 1, ?_, ?_⟩
      · intro h0
        have := congrArg (Polynomial.eval 0) h0
        simp [hn_pos.ne'] at this
      · simp [hξp.pow_eq_one]
    let K : IntermediateField F (AlgebraicClosure F) := IntermediateField.adjoin F {ξ}
    have : FiniteDimensional F K :=
      IntermediateField.adjoin.finiteDimensional (halg.isIntegral)
    have : Finite K := Module.finite_of_finite F
    let : Fintype K := Fintype.ofFinite K
    let : DecidableEq F := Classical.decEq F
    let ξK : K := ⟨ξ, IntermediateField.mem_adjoin_simple_self F ξ⟩
    have hξK : IsPrimitiveRoot ξK n := (isPrimitiveRoot_map K.val.toRingHom hn_pos).1 hξp
    have hres := h F K ξK q m δ hcard hm4 hme hξK hδ2 hδhi
    have hC1 : Audit.A3722.bchCode F ξK q n δ 1 = Audit.A3722s4.bchCode F n q 1 δ ξ := by
      rw [bchCode_eq_of_algHom K.val ξK q n δ 1,
        bchCode_s4_eq ξ hcop hn_pos hδ2 hξp.pow_eq_one]
      rfl
    have hC0 : Audit.A3722.bchCode F ξK q n (δ + 1) 0 = Audit.A3722s4.bchCode F n q 0 (δ + 1) ξ := by
      rw [bchCode_eq_of_algHom K.val ξK q n (δ + 1) 0,
        bchCode_s4_eq ξ hcop hn_pos (by omega) hξp.pow_eq_one]
      rfl
    have hδhi' : δ ≤ q ^ ((m - 1) / 2 + 1) := hδhi
    have hbm0 : 2 * m * (δ - δ / q) ≤ q ^ m := param_bound_le hq_ge2 hm4 hme hδhi'
    have hbm1 : 2 * m * (δ - 1 - (δ - 1) / q) ≤ q ^ m + 1 := by
      have h1 : δ - 1 ≤ q ^ ((m - 1) / 2 + 1) := (Nat.sub_le δ 1).trans hδhi'
      exact (param_bound_le hq_ge2 hm4 hme h1).trans (Nat.le_succ _)
    obtain ⟨hk1, hd1, hk0, hd0⟩ := hres
    rw [hC1] at hk1 hd1
    rw [hC0] at hk0 hd0
    refine ⟨?_, (minDistGe_iff_minDistAtLeast _ _).1 hd1,
      ?_, (minDistGe_iff_minDistAtLeast _ _).1 hd0⟩
    · zify [hbm1, show (δ - 1) / q ≤ δ - 1 from Nat.div_le_self _ _, show 1 ≤ δ by omega] at hk1 ⊢
      exact hk1
    · zify [hbm0, show δ / q ≤ δ from Nat.div_le_self _ _] at hk0 ⊢
      exact hk0
  · intro h F K _ _ _ _ _ _ ξ q m δ hcard hm4 hme hξ hδ2 hδhi
    let n := q ^ m + 1
    have hn_pos : 0 < n := Nat.succ_pos _
    have hq_ge2 : 2 ≤ q := by rw [← hcard]; exact Fintype.one_lt_card
    have hpp : Audit.A3722s4.PrimePowerNat q := hcard ▸ primePowerNat_of_fintype_field F
    have hcop : Nat.Coprime q n := by
      have hm_pos : 0 < m := by omega
      have h1 : Nat.Coprime (1 + q * q ^ (m - 1)) q := by simp
      have h2 : q * q ^ (m - 1) = q ^ m := by rw [← pow_succ', show m - 1 + 1 = m by omega]
      rw [h2, add_comm] at h1
      exact h1.symm
    have : FiniteDimensional F K := by infer_instance
    let φ : K →ₐ[F] AlgebraicClosure F := IsAlgClosed.lift (M := AlgebraicClosure F)
    have hξ' : Audit.A3722s4.IsPrimNthRoot (φ ξ) n :=
      (isPrimNthRoot_iff hn_pos).2 ((isPrimitiveRoot_map φ.toRingHom hn_pos).2 hξ)
    have hres := h F q m δ hcard hpp (by omega) hδ2 hδhi hme hm4 hcop (φ ξ) hξ'
    have hC1 : Audit.A3722.bchCode F ξ q n δ 1 = Audit.A3722s4.bchCode F n q 1 δ (φ ξ) := by
      rw [bchCode_eq_of_algHom φ ξ q n δ 1,
        bchCode_s4_eq (φ ξ) hcop hn_pos hδ2 hξ'.1]
    have hC0 : Audit.A3722.bchCode F ξ q n (δ + 1) 0 = Audit.A3722s4.bchCode F n q 0 (δ + 1) (φ ξ) := by
      rw [bchCode_eq_of_algHom φ ξ q n (δ + 1) 0,
        bchCode_s4_eq (φ ξ) hcop hn_pos (by omega) hξ'.1]
    have hbm0 : 2 * m * (δ - δ / q) ≤ q ^ m := param_bound_le hq_ge2 hm4 hme hδhi
    have hbm1 : 2 * m * (δ - 1 - (δ - 1) / q) ≤ q ^ m + 1 := by
      have h1 : δ - 1 ≤ q ^ ((m - 1) / 2 + 1) := (Nat.sub_le δ 1).trans hδhi
      exact (param_bound_le hq_ge2 hm4 hme h1).trans (Nat.le_succ _)
    obtain ⟨hk1, hd1, hk0, hd0⟩ := hres
    rw [← hC1] at hk1 hd1
    rw [← hC0] at hk0 hd0
    refine ⟨?_, (minDistGe_iff_minDistAtLeast _ _).2 hd1,
      ?_, (minDistGe_iff_minDistAtLeast _ _).2 hd0⟩
    · rw [hk1]
      zify [hbm1, show (δ - 1) / q ≤ δ - 1 from Nat.div_le_self _ _, show 1 ≤ δ by omega]
    · rw [hk0]
      zify [hbm0, show δ / q ≤ δ from Nat.div_le_self _ _]

end Sub.S3722s4
