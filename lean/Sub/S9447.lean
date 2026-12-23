import Mathlib
import Audit.A5924

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9447

open Audit.A5924

lemma auxCoprimeOneAddPow {p s r : ℕ} (hp : p.Prime) (hs : 1 ≤ s) :
    Nat.Coprime (1 + p ^ s) (p ^ (s + r)) := by
  apply Nat.Coprime.pow_right
  rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hp]
  intro hdvd
  have hps : p ∣ p ^ s := dvd_pow_self p (by omega)
  have h1 : (p : ℤ) ∣ 1 := by
    have hdvd' : (p : ℤ) ∣ ((1 + p ^ s : ℕ) : ℤ) := by exact_mod_cast hdvd
    have hps' : (p : ℤ) ∣ ((p ^ s : ℕ) : ℤ) := by exact_mod_cast hps
    have hsub := dvd_sub hdvd' hps'
    simpa using hsub
  exact hp.not_dvd_one (by exact_mod_cast h1)

lemma auxOrderOneAddPow {p s r : ℕ} (hp : p.Prime) (hs : s + 2 ≤ p * s) :
    orderOf (ZMod.unitOfCoprime (1 + p ^ s)
      (auxCoprimeOneAddPow (r := r) hp (by
        by_contra h
        interval_cases s
        simp at hs)) : (ZMod (p ^ (s + r)))ˣ) = p ^ r := by
  have h := ZMod.orderOf_one_add_mul_prime_pow hp s hs 1
    (by intro h; exact hp.not_dvd_one (by exact_mod_cast h)) r
  rw [← orderOf_units]
  have hval : ((ZMod.unitOfCoprime (1 + p ^ s)
      (auxCoprimeOneAddPow (r := r) hp (by
        by_contra h
        interval_cases s
        simp at hs)) : (ZMod (p ^ (s + r)))ˣ) : ZMod (p ^ (s + r))) =
      1 + (p : ZMod (p ^ (s + r))) ^ s := by
    simp only [ZMod.coe_unitOfCoprime, Nat.cast_add, Nat.cast_one, Nat.cast_pow]
  rw [hval]
  have h2 : orderOf (1 + (p : ZMod (p ^ (r + s))) ^ s) = p ^ r := by
    simpa only [Int.cast_one, mul_one] using h
  rw [add_comm r s] at h2
  exact h2

lemma auxUnitsMapOneAddPow {p s r : ℕ} (hp : p.Prime) (hs : 1 ≤ s) :
    ZMod.unitsMap (pow_dvd_pow p (Nat.le_add_right s r))
      (ZMod.unitOfCoprime (1 + p ^ s) (auxCoprimeOneAddPow hp hs)) = 1 := by
  ext1
  simp only [ZMod.unitsMap_val, ZMod.coe_unitOfCoprime, Units.val_one]
  rw [ZMod.cast_natCast]
  have hcast : ((1 + p ^ s : ℕ) : ZMod (p ^ s)) = 1 := by
    push_cast
    rw [← Nat.cast_pow, ZMod.natCast_self, add_zero]
  exact hcast
  exact pow_dvd_pow p (Nat.le_add_right s r)

lemma auxCardUnitsPow {p n : ℕ} (hp : p.Prime) (hn : 0 < n) :
    Nat.card (ZMod (p ^ n))ˣ = p ^ (n - 1) * (p - 1) := by
  haveI : NeZero (p ^ n) := ⟨pow_ne_zero n hp.ne_zero⟩
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
    Nat.totient_prime_pow hp hn]

lemma auxKernelCard {p s r : ℕ} (hp : p.Prime) (hs : 1 ≤ s) :
    Nat.card (ZMod.unitsMap (pow_dvd_pow p (Nat.le_add_right s r))).ker = p ^ r := by
  set φ := ZMod.unitsMap (pow_dvd_pow p (Nat.le_add_right s r)) with hφ
  haveI : NeZero (p ^ (s + r)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hsurj : Function.Surjective φ := ZMod.unitsMap_surjective _
  have hrange : φ.range = ⊤ := MonoidHom.range_eq_top.mpr hsurj
  have hcard := Subgroup.card_eq_card_quotient_mul_card_subgroup φ.ker
  have hquot : Nat.card ((ZMod (p ^ (s + r)))ˣ ⧸ φ.ker) =
      Nat.card (ZMod (p ^ s))ˣ := by
    rw [Nat.card_congr (QuotientGroup.quotientKerEquivRange φ).toEquiv, hrange]
    exact Nat.card_congr (Subgroup.topEquiv).toEquiv
  rw [hquot, auxCardUnitsPow hp (by omega), auxCardUnitsPow hp hs] at hcard
  have hpos : 0 < p ^ (s - 1) * (p - 1) := by
    apply Nat.mul_pos (pow_pos hp.pos _)
    have hp2 := hp.two_le
    omega
  have hexp : s + r - 1 = (s - 1) + r := by omega
  rw [hexp, pow_add] at hcard
  have hcard' : p ^ (s - 1) * (p - 1) * p ^ r =
      p ^ (s - 1) * (p - 1) * Nat.card φ.ker := by
    rw [← hcard]
    ring
  exact (Nat.mul_left_cancel hpos hcard').symm

lemma auxExistsPow {p s r : ℕ} (hp : p.Prime) (hs : s + 2 ≤ p * s)
    (Z : (ZMod (p ^ (s + r)))ˣ)
    (hZ : ZMod.unitsMap (pow_dvd_pow p (Nat.le_add_right s r)) Z = 1) :
    ∃ f : ℤ, (ZMod.unitOfCoprime (1 + p ^ s)
      (auxCoprimeOneAddPow (r := r) hp (by
        by_contra h
        interval_cases s
        simp at hs)) : (ZMod (p ^ (s + r)))ˣ) ^ f = Z := by
  set A : (ZMod (p ^ (s + r)))ˣ := ZMod.unitOfCoprime (1 + p ^ s)
    (auxCoprimeOneAddPow (r := r) hp (by
      by_contra h
      interval_cases s
      simp at hs)) with hA
  set φ := ZMod.unitsMap (pow_dvd_pow p (Nat.le_add_right s r)) with hφ
  have hs1 : 1 ≤ s := by
    by_contra h
    interval_cases s
    simp at hs
  have hAker : A ∈ φ.ker := by
    rw [MonoidHom.mem_ker]
    exact auxUnitsMapOneAddPow hp hs1
  have hle : Subgroup.zpowers A ≤ φ.ker := Subgroup.zpowers_le.mpr hAker
  have hcardle : Nat.card φ.ker ≤ Nat.card (Subgroup.zpowers A) := by
    rw [auxKernelCard hp hs1, Nat.card_zpowers, auxOrderOneAddPow hp hs]
  have heq : Subgroup.zpowers A = φ.ker :=
    Subgroup.eq_of_le_of_card_ge hle hcardle
  have hZmem : Z ∈ Subgroup.zpowers A := by
    rw [heq, MonoidHom.mem_ker]
    exact hZ
  obtain ⟨f, hf⟩ := Subgroup.mem_zpowers_iff.mp hZmem
  exact ⟨f, hf⟩

lemma auxUnitOfInt {m : ℕ} (z : ℤ) (hz : IsCoprime z (m : ℤ)) :
    ∃ Z : (ZMod m)ˣ, (Z : ZMod m) = (z : ZMod m) := by
  have hunit : IsUnit (z : ZMod m) := by
    rw [ZMod.isUnit_intCast_iff_isCoprime]
    exact hz.symm
  obtain ⟨Z, hZ⟩ := hunit
  exact ⟨Z, hZ⟩

lemma auxExpCongIff {b z : ℤ} {m : ℕ} (hm : m ≠ 0)
    (hb : IsCoprime b (m : ℤ)) (hz : IsCoprime z (m : ℤ))
    (B Z : (ZMod m)ˣ) (hB : (B : ZMod m) = (b : ZMod m))
    (hZ : (Z : ZMod m) = (z : ZMod m)) (e : ℤ) :
    expCong b z (m : ℤ) e ↔ B ^ e = Z := by
  have hmodeq : expCong b z (m : ℤ) e ↔
      (b : ZMod m) ^ e.toNat = (z : ZMod m) * (b : ZMod m) ^ (-e).toNat := by
    unfold expCong
    rw [← ZMod.intCast_eq_intCast_iff]
    push_cast
    rfl
  rw [hmodeq]
  constructor
  · intro h
    apply Units.ext
    rw [hZ]
    by_cases he : 0 ≤ e
    · have h1 : (-e).toNat = 0 := by omega
      rw [h1] at h
      simp at h
      have hpow : ((B ^ e : (ZMod m)ˣ) : ZMod m) = (b : ZMod m) ^ e.toNat := by
        obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le he
        subst hn
        simp [hB]
      rw [hpow, h]
    · have h1 : e.toNat = 0 := by omega
      rw [h1] at h
      simp at h
      have hpow : ((B ^ e : (ZMod m)ˣ) : ZMod m) =
          ((B ^ (-e).toNat : (ZMod m)ˣ)⁻¹ : (ZMod m)ˣ) := by
        congr 1
        rw [← zpow_natCast, Int.toNat_of_nonneg (by omega : 0 ≤ -e)]
        simp
      rw [hpow]
      have hBpow : ((B ^ (-e).toNat : (ZMod m)ˣ) : ZMod m) =
          (b : ZMod m) ^ (-e).toNat := by simp [hB]
      have hmul : (z : ZMod m) * (b : ZMod m) ^ (-e).toNat = 1 := h.symm
      have hinv : ((B ^ (-e).toNat : (ZMod m)ˣ)⁻¹ : (ZMod m)ˣ) =
          (z : ZMod m) := by
        have h2 : (z : ZMod m) * ((B ^ (-e).toNat : (ZMod m)ˣ) : ZMod m) = 1 := by
          rw [hBpow]
          exact hmul
        have h3 := congrArg (fun x : ZMod m => x * ((B ^ (-e).toNat : (ZMod m)ˣ)⁻¹ : (ZMod m)ˣ)) h2
        rw [mul_assoc] at h3
        have hinvmul : ((B ^ (-e).toNat : (ZMod m)ˣ) : ZMod m) *
            ((B ^ (-e).toNat : (ZMod m)ˣ)⁻¹ : (ZMod m)ˣ) = 1 := by
          rw [Units.mul_inv]
        rw [hinvmul, mul_one, one_mul] at h3
        exact h3.symm
      exact hinv
  · intro h
    have hval : ((B ^ e : (ZMod m)ˣ) : ZMod m) = (z : ZMod m) := by
      rw [h, hZ]
    by_cases he : 0 ≤ e
    · have h1 : (-e).toNat = 0 := by omega
      rw [h1]
      simp
      have hpow : ((B ^ e : (ZMod m)ˣ) : ZMod m) = (b : ZMod m) ^ e.toNat := by
        obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le he
        subst hn
        simp [hB]
      rw [← hpow, hval]
    · have h1 : e.toNat = 0 := by omega
      rw [h1]
      simp
      have hpow : ((B ^ e : (ZMod m)ˣ) : ZMod m) =
          ((B ^ (-e).toNat : (ZMod m)ˣ)⁻¹ : (ZMod m)ˣ) := by
        congr 1
        rw [← zpow_natCast, Int.toNat_of_nonneg (by omega : 0 ≤ -e)]
        simp
      rw [hpow] at hval
      have hBpow : ((B ^ (-e).toNat : (ZMod m)ˣ) : ZMod m) =
          (b : ZMod m) ^ (-e).toNat := by simp [hB]
      have h2 := congrArg (fun x : ZMod m => x * ((B ^ (-e).toNat : (ZMod m)ˣ) : ZMod m)) hval
      have hinvmul : ((B ^ (-e).toNat : (ZMod m)ˣ)⁻¹ : (ZMod m)ˣ) *
          ((B ^ (-e).toNat : (ZMod m)ˣ) : ZMod m) = 1 := by
        rw [Units.inv_mul]
      rw [hinvmul, hBpow] at h2
      exact h2

lemma auxEvenOfExpCong {b z : ℤ} {m d : ℕ} (hdvd : (d : ℤ) ∣ (m : ℤ))
    (hz : Int.ModEq d z 1) (hpow : ∀ k : ℕ, Int.ModEq d (b ^ k) (if Even k then 1 else b))
    (hb : ¬ Int.ModEq d b 1) {e : ℤ} (h : expCong b z m e) : Even e := by
  unfold expCong at h
  have hmod : Int.ModEq d (b ^ e.toNat) (z * b ^ (-e).toNat) :=
    h.of_dvd hdvd
  have hright : Int.ModEq d (z * b ^ (-e).toNat) (b ^ (-e).toNat) := by
    calc Int.ModEq d (z * b ^ (-e).toNat) (1 * b ^ (-e).toNat) :=
          Int.ModEq.mul_right _ hz
      _ = b ^ (-e).toNat := by ring
  have heq : Int.ModEq d (b ^ e.toNat) (b ^ (-e).toNat) := hmod.trans hright
  have hpar : Even e.toNat ↔ Even (-e).toNat := by
    constructor
    · intro h1
      by_contra h2
      have h1eq := hpow e.toNat
      rw [if_pos h1] at h1eq
      have h2eq := hpow (-e).toNat
      rw [if_neg h2] at h2eq
      exact hb (h1eq.symm.trans (heq.trans h2eq)).symm
    · intro h2
      by_contra h1
      have h1eq := hpow e.toNat
      rw [if_neg h1] at h1eq
      have h2eq := hpow (-e).toNat
      rw [if_pos h2] at h2eq
      exact hb (h1eq.symm.trans (heq.trans h2eq))
  by_cases he : 0 ≤ e
  · have h2 : Even (-e).toNat := by
      simp [Int.toNat_of_nonpos (by omega : -e ≤ 0)]
    have h1 : Even e.toNat := hpar.mpr h2
    rw [← Int.toNat_of_nonneg he]
    obtain ⟨j, hj⟩ := h1
    refine ⟨(j : ℤ), ?_⟩
    rw [hj]
    push_cast
    ring
  · have h1 : Even e.toNat := by
      simp [Int.toNat_of_nonpos (by omega : e ≤ 0)]
    have h2 : Even (-e).toNat := hpar.mp h1
    have hneg : Even (-e) := by
      rw [← Int.toNat_of_nonneg (by omega : 0 ≤ -e)]
      obtain ⟨j, hj⟩ := h2
      refine ⟨(j : ℤ), ?_⟩
      rw [hj]
      push_cast
      ring
    obtain ⟨j, hj⟩ := hneg
    exact ⟨-j, by linarith⟩

lemma auxParity {b d : ℤ} (h : Int.ModEq d (b ^ 2) 1) (k : ℕ) :
    Int.ModEq d (b ^ k) (if Even k then 1 else b) := by
  rcases Nat.even_or_odd k with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · have heven : Even (j + j) := ⟨j, by ring⟩
    rw [if_pos heven]
    have hpow : b ^ (j + j) = (b ^ 2) ^ j := by
      rw [← pow_mul]
      congr 1
      ring
    rw [hpow]
    simpa using Int.ModEq.pow j h
  · have hodd : ¬ Even (2 * j + 1) := by
      simp [Nat.even_add_one, Nat.even_mul]
    rw [if_neg hodd]
    have hpow : b ^ (2 * j + 1) = b * (b ^ 2) ^ j := by
      rw [pow_succ, ← pow_mul]
      ring
    rw [hpow]
    calc Int.ModEq d (b * (b ^ 2) ^ j) (b * 1) :=
          Int.ModEq.mul_left b (by simpa using Int.ModEq.pow j h)
      _ = b := by ring

lemma auxCoprimeIntPow {p s r : ℕ} (hp : p.Prime) (hs : 1 ≤ s)
    {a : ℤ} (ha : ¬ (p : ℤ) ∣ a) :
    IsCoprime a ((p ^ (s + r) : ℕ) : ℤ) := by
  have hnat : Nat.Coprime a.natAbs (p ^ (s + r)) := by
    rw [Nat.coprime_pow_right_iff (by omega : 0 < s + r),
      Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hp]
    intro hdvd
    apply ha
    exact Int.natCast_dvd.mpr (by simpa using hdvd)
  exact (Int.isCoprime_iff_nat_coprime).mpr (by simpa using hnat)

lemma auxUnitsMapUnitOfCoprime {a m n : ℕ} (h : m ∣ n)
    (ha : Nat.Coprime a n) (ha' : Nat.Coprime a m) :
    ZMod.unitsMap h (ZMod.unitOfCoprime a ha) = ZMod.unitOfCoprime a ha' := by
  ext1
  simp only [ZMod.unitsMap_val, ZMod.coe_unitOfCoprime]
  exact ZMod.cast_natCast h a

lemma auxCase {p s r : ℕ} {b z : ℤ} (hp : p.Prime) (hs : s + 2 ≤ p * s)
    (hzmod : Int.ModEq ((p ^ s : ℕ) : ℤ) z 1)
    (hbsq : b ^ 2 = 1 + (p : ℤ) ^ s)
    (hbne : ¬ Int.ModEq ((p ^ s : ℕ) : ℤ) b 1) :
    ∃ f0 : ℤ,
      (∀ e : ℤ, expCong b z ((p ^ (s + r) : ℕ) : ℤ) e ↔
        Int.ModEq (2 * (p : ℤ) ^ r) e (2 * f0)) ∧
      (∀ t : ℕ, t ≤ r → Int.ModEq ((p ^ (s + t) : ℕ) : ℤ) z 1 →
        (p : ℤ) ^ t ∣ f0) := by
  have hs1 : 1 ≤ s := by
    by_contra h
    interval_cases s
    simp at hs
  have hpdvd : (p : ℤ) ∣ (p : ℤ) ^ s := dvd_pow_self _ (by omega)
  have hzcop : IsCoprime z ((p ^ (s + r) : ℕ) : ℤ) := by
    apply auxCoprimeIntPow hp hs1
    intro hdvd
    have hmodp : Int.ModEq p z 1 := by
      apply hzmod.of_dvd
      have hdvd : p ^ 1 ∣ p ^ s := pow_dvd_pow p hs1
      exact_mod_cast (by simpa using hdvd : p ∣ p ^ s)
    have hz0 : Int.ModEq p z 0 := by
      rw [Int.modEq_zero_iff_dvd]
      exact hdvd
    have h10 : Int.ModEq p 1 0 := hmodp.symm.trans hz0
    rw [Int.modEq_zero_iff_dvd] at h10
    exact hp.not_dvd_one (by exact_mod_cast h10)
  have hbcop : IsCoprime b ((p ^ (s + r) : ℕ) : ℤ) := by
    apply auxCoprimeIntPow hp hs1
    intro hdvd
    have h1 : (p : ℤ) ∣ 1 := by
      have h2 : (p : ℤ) ∣ b ^ 2 - (p : ℤ) ^ s :=
        dvd_sub (dvd_pow hdvd (by norm_num : 2 ≠ 0)) hpdvd
      rw [hbsq] at h2
      simpa using h2
    exact hp.not_dvd_one (by exact_mod_cast h1)
  obtain ⟨B, hB⟩ := auxUnitOfInt b hbcop
  obtain ⟨Z, hZ⟩ := auxUnitOfInt z hzcop
  set A := ZMod.unitOfCoprime (1 + p ^ s) (auxCoprimeOneAddPow hp hs1) with hA
  have hBsq : B ^ 2 = A := by
    apply Units.ext
    simp only [Units.val_pow_eq_pow_val, hB, hA, ZMod.coe_unitOfCoprime]
    have hcast := congrArg (fun x : ℤ => (x : ZMod (p ^ (s + r)))) hbsq
    push_cast at hcast
    convert hcast using 1
    push_cast
    ring
  have hZker : ZMod.unitsMap (pow_dvd_pow p (Nat.le_add_right s r)) Z = 1 := by
    ext1
    simp only [ZMod.unitsMap_val, hZ, Units.val_one]
    rw [show ((z : ZMod (p ^ (s + r))).cast : ZMod (p ^ s)) = (z : ZMod (p ^ s)) from
      ZMod.cast_intCast _ z,
      show (1 : ZMod (p ^ s)) = ((1 : ℤ) : ZMod (p ^ s)) by simp,
      ZMod.intCast_eq_intCast_iff]
    exact hzmod
    exact pow_dvd_pow p (Nat.le_add_right s r)
  obtain ⟨f0, hf0⟩ := auxExistsPow hp hs Z hZker
  refine ⟨f0, ?_, ?_⟩
  · intro e
    have hiff : expCong b z ((p ^ (s + r) : ℕ) : ℤ) e ↔ B ^ e = Z :=
      auxExpCongIff (pow_ne_zero _ hp.ne_zero) hbcop hzcop B Z hB hZ e
    rw [hiff]
    constructor
    · intro hBe
      have hexp : expCong b z ((p ^ (s + r) : ℕ) : ℤ) e := hiff.mpr hBe
      have heven : Even e := by
        apply auxEvenOfExpCong (d := p ^ s) _ hzmod _ hbne hexp
        · exact_mod_cast pow_dvd_pow p (Nat.le_add_right s r)
        · intro k
          apply auxParity _ k
          rw [hbsq]
          have : Int.ModEq ((p ^ s : ℕ) : ℤ) ((p : ℤ) ^ s) 0 := by
            rw [Int.modEq_zero_iff_dvd]
            exact_mod_cast dvd_rfl
          calc Int.ModEq ((p ^ s : ℕ) : ℤ) (1 + (p : ℤ) ^ s) (1 + 0) :=
                Int.ModEq.add_left 1 this
            _ = 1 := by ring
      obtain ⟨f, rfl⟩ := heven
      have hAf : A ^ f = Z := by
        have h2 : B ^ (f + f) = (B ^ 2) ^ f := by
          have h3 : B ^ (f + f) = (B ^ (2 : ℤ)) ^ f := by
            rw [← zpow_mul]
            congr 1
            ring
          rw [h3]
          norm_num
        rw [h2, hBsq] at hBe
        exact hBe
      have hcong : Int.ModEq (p ^ r) f f0 := by
        have h := (zpow_eq_zpow_iff_modEq).mp (hAf.trans hf0.symm)
        rwa [auxOrderOneAddPow hp hs] at h
      obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp hcong
      rw [Int.modEq_iff_dvd]
      use k
      have hk' : (p : ℤ) ^ r * k = f0 - f := by
        rw [← hk]
      linarith [hk']
    · intro hcong
      obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp hcong
      have he : e = 2 * (f0 + (p : ℤ) ^ r * (-k)) := by
        have hk' : 2 * f0 - e = 2 * (p : ℤ) ^ r * k := by
          rw [← hk]
        linarith [hk']
      rw [he]
      have hpow : B ^ (2 * (f0 + (p : ℤ) ^ r * (-k))) =
          A ^ (f0 + (p : ℤ) ^ r * (-k)) := by
        have h3 : B ^ (2 * (f0 + (p : ℤ) ^ r * (-k))) =
            (B ^ (2 : ℤ)) ^ (f0 + (p : ℤ) ^ r * (-k)) := by
          rw [zpow_mul]
        rw [h3]
        norm_num [hBsq]
      rw [hpow, zpow_add, zpow_mul]
      have hAord : A ^ ((p : ℤ) ^ r) = 1 := by
        rw [← orderOf_dvd_iff_zpow_eq_one, auxOrderOneAddPow hp hs]
        push_cast
        exact dvd_rfl
      rw [hAord, one_zpow, mul_one]
      exact hf0
  · intro t ht hzt
    have hmapA : ZMod.unitsMap (pow_dvd_pow p (by omega : s + t ≤ s + r)) A =
        ZMod.unitOfCoprime (1 + p ^ s) (auxCoprimeOneAddPow hp hs1) :=
      auxUnitsMapUnitOfCoprime _ _ _
    have hmapZ : ZMod.unitsMap (pow_dvd_pow p (by omega : s + t ≤ s + r)) Z = 1 := by
      ext1
      simp only [ZMod.unitsMap_val, hZ, Units.val_one]
      rw [show ((z : ZMod (p ^ (s + r))).cast : ZMod (p ^ (s + t))) =
          (z : ZMod (p ^ (s + t))) from ZMod.cast_intCast _ z,
        show (1 : ZMod (p ^ (s + t))) = ((1 : ℤ) : ZMod (p ^ (s + t))) by simp,
        ZMod.intCast_eq_intCast_iff]
      exact hzt
      exact pow_dvd_pow p (by omega : s + t ≤ s + r)
    have hred := congrArg (ZMod.unitsMap (pow_dvd_pow p (by omega : s + t ≤ s + r))) hf0
    simp only [map_zpow] at hred
    rw [hmapA, hmapZ] at hred
    rw [← orderOf_dvd_iff_zpow_eq_one, auxOrderOneAddPow hp hs] at hred
    exact_mod_cast hred

theorem prove_claim_4 : claim_4 := by
  constructor
  · intro z hz u hu
    obtain ⟨f0, hiff, hval⟩ := auxCase (p := 2) (s := 3) (r := u - 3)
      (b := 3) (z := z) (by norm_num) (by norm_num)
      (by exact hz) (by norm_num) (by norm_num [Int.ModEq])
    refine ⟨2 * f0, ?_, ?_⟩
    · intro e
      have h := hiff e
      have hmod : ((2 ^ (3 + (u - 3)) : ℕ) : ℤ) = (2 : ℤ) ^ u := by
        rw [show 3 + (u - 3) = u by omega]
        push_cast
        rfl
      rw [hmod] at h
      have hpow : (2 : ℤ) * (2 : ℤ) ^ (u - 3) = (2 : ℤ) ^ (u - 2) := by
        rw [← pow_succ']
        congr 1
        omega
      convert h using 2
      push_cast
      exact hpow.symm
    · intro x hx hzx
      by_cases hx3 : x ≤ 3
      · have h1 : (2 : ℤ) ^ x ∣ (2 : ℤ) ^ 3 := pow_dvd_pow 2 hx3
        have h2 : (2 : ℤ) ^ 3 ∣ 4 * (2 * f0) := by
          use f0
          ring
        exact dvd_trans h1 h2
      · have ht : x - 3 ≤ u - 3 := by omega
        have hzt : Int.ModEq ((2 ^ (3 + (x - 3)) : ℕ) : ℤ) z 1 := by
          rw [show 3 + (x - 3) = x by omega]
          exact_mod_cast hzx
        obtain ⟨k, hk⟩ := hval (x - 3) ht hzt
        use k
        rw [hk]
        have hpow : (2 : ℤ) ^ x = 8 * (2 : ℤ) ^ (x - 3) := by
          rw [show (8 : ℤ) = (2 : ℤ) ^ 3 by norm_num, ← pow_add]
          congr 1
          omega
        rw [hpow]
        ring
  · intro z hz v hv
    obtain ⟨f0, hiff, hval⟩ := auxCase (p := 3) (s := 1) (r := v - 1)
      (b := 2) (z := z) (by norm_num) (by norm_num)
      (by exact hz) (by norm_num) (by norm_num [Int.ModEq])
    refine ⟨2 * f0, ?_, ?_⟩
    · intro e
      have h := hiff e
      have hmod : ((3 ^ (1 + (v - 1)) : ℕ) : ℤ) = (3 : ℤ) ^ v := by
        rw [show 1 + (v - 1) = v by omega]
        push_cast
        rfl
      rw [hmod] at h
      exact h
    · intro y hy hzy
      by_cases hy0 : y = 0
      · subst hy0
        simp
        use 3 * f0
        ring
      · have ht : y - 1 ≤ v - 1 := by omega
        have hzt : Int.ModEq ((3 ^ (1 + (y - 1)) : ℕ) : ℤ) z 1 := by
          rw [show 1 + (y - 1) = y by omega]
          exact_mod_cast hzy
        obtain ⟨k, hk⟩ := hval (y - 1) ht hzt
        use k
        rw [hk]
        have hpow : (3 : ℤ) ^ y = 3 * (3 : ℤ) ^ (y - 1) := by
          rw [← pow_succ']
          congr 1
          omega
        rw [hpow]
        ring

end Sub.S9447
