import Mathlib
import Audit.A3774
import Audit.A3774s6

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3774s6

private structure Carrier (n : ℕ) where
  val : Fin n
  deriving DecidableEq

private def carrierEquivFin (n : ℕ) : Carrier n ≃ Fin n :=
  ⟨Carrier.val, Carrier.mk, fun ⟨_⟩ => rfl, fun _ => rfl⟩

private instance (n : ℕ) : Fintype (Carrier n) :=
  Fintype.ofEquiv (Fin n) (carrierEquivFin n).symm

private lemma etaQ_eq_quadraticChar {K : Type*} [Field K] [Fintype K] [DecidableEq K] (a : K) :
    Audit.A3774s6.etaQ a = quadraticChar K a := by
  unfold Audit.A3774s6.etaQ
  by_cases ha : a = 0
  · simp [ha]
  · simp only [ha, ↓reduceIte]
    by_cases hsq : IsSquare a
    · have hex : ∃ y : K, y ^ 2 = a := by
        rcases hsq with ⟨y, rfl⟩
        exact ⟨y, by ring⟩
      simp [hex, (quadraticChar_one_iff_isSquare ha).mpr hsq]
    · have hnex : ¬ ∃ y : K, y ^ 2 = a := by
        rintro ⟨y, rfl⟩
        exact hsq ⟨y, by ring⟩
      simp [hnex, quadraticChar_neg_one_iff_not_isSquare.mpr hsq]

private lemma cDeltaFn_eq_cDDT {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (d : ℕ) (c a b : F) :
    Audit.A3774s6.cDeltaFn d c a b = Audit.A3774.cDDT (fun x : F => x ^ d) c a b := by
  unfold Audit.A3774s6.cDeltaFn Audit.A3774.cDDT
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  congr 1

private lemma cOmegaFn_eq_cOmega {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (d : ℕ) (c : F) (i : ℕ) :
    Audit.A3774s6.cOmegaFn d c i = Audit.A3774.cOmega (fun x : F => x ^ d) c i := by
  unfold Audit.A3774s6.cOmegaFn Audit.A3774.cOmega
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  congr 1
  ext b
  simp [cDeltaFn_eq_cDDT]

private lemma frobTrace_eq_ecTrace {F : Type} [Field F] [Fintype F] [DecidableEq F] (c : F) :
    Audit.A3774s6.frobTrace c = Audit.A3774.ecTrace c := by
  unfold Audit.A3774s6.frobTrace Audit.A3774.ecTrace
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rfl

private lemma ringEquiv_quadraticChar {F K : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Field K] [Fintype K] [DecidableEq K] (e : F ≃+* K) (a : F) :
    quadraticChar K (e a) = quadraticChar F a := by
  by_cases ha : a = 0
  · simp [ha]
  · have hea : e a ≠ 0 := by
      intro h
      exact ha (e.injective (by simpa using h))
    by_cases hsq : IsSquare a
    · have hsq' : IsSquare (e a) := hsq.map e
      rw [(quadraticChar_one_iff_isSquare ha).mpr hsq,
        (quadraticChar_one_iff_isSquare hea).mpr hsq']
    · have hsq' : ¬ IsSquare (e a) := by
        rintro ⟨y, hy⟩
        apply hsq
        refine ⟨e.symm y, e.injective ?_⟩
        simp [hy]
      rw [quadraticChar_neg_one_iff_not_isSquare.mpr hsq,
        quadraticChar_neg_one_iff_not_isSquare.mpr hsq']

private lemma ringEquiv_cDeltaFn {F K : Type*} [Field F] [Fintype F] [Field K] [Fintype K]
    (e : F ≃+* K) (d : ℕ) (c a b : F) :
    Audit.A3774s6.cDeltaFn d (e c) (e a) (e b) = Audit.A3774s6.cDeltaFn d c a b := by
  unfold Audit.A3774s6.cDeltaFn
  refine Nat.card_congr ?_
  refine ⟨fun ⟨x, hx⟩ => ⟨e.symm x, ?_⟩, fun ⟨x, hx⟩ => ⟨e x, ?_⟩, ?_, ?_⟩
  · apply e.injective
    simpa [map_sub, map_add, map_mul, map_pow] using hx
  · simpa [map_sub, map_add, map_mul, map_pow] using congrArg e hx
  · intro ⟨x, hx⟩
    ext
    simp
  · intro ⟨x, hx⟩
    ext
    simp

private lemma ringEquiv_cOmegaFn {F K : Type*} [Field F] [Fintype F] [Field K] [Fintype K]
    (e : F ≃+* K) (d : ℕ) (c : F) (i : ℕ) :
    Audit.A3774s6.cOmegaFn d (e c) i = Audit.A3774s6.cOmegaFn d c i := by
  unfold Audit.A3774s6.cOmegaFn
  refine Nat.card_congr ?_
  refine ⟨fun ⟨b, hb⟩ => ⟨e.symm b, ?_⟩, fun ⟨b, hb⟩ => ⟨e b, ?_⟩, ?_, ?_⟩
  · rw [Set.mem_ofPred_eq] at hb ⊢
    have h1 := ringEquiv_cDeltaFn e d c 1 (e.symm b)
    simp only [map_one, e.apply_symm_apply] at h1
    rw [← h1]
    exact hb
  · rw [Set.mem_ofPred_eq] at hb ⊢
    rw [← map_one e, ringEquiv_cDeltaFn]
    exact hb
  · intro ⟨b, hb⟩
    ext
    simp
  · intro ⟨b, hb⟩
    ext
    simp

private lemma ringEquiv_frobTrace {F K : Type*} [Field F] [Fintype F] [Field K] [Fintype K]
    (e : F ≃+* K) (c : F) :
    Audit.A3774s6.frobTrace (e c) = Audit.A3774s6.frobTrace c := by
  unfold Audit.A3774s6.frobTrace
  have hcard : Fintype.card K = Fintype.card F := Fintype.card_congr e.toEquiv.symm
  have hpts : Nat.card {p : K × K | p.2 ^ 2 = p.1 * (p.1 - 1) * (p.1 - (e c) ^ 2)} =
      Nat.card {p : F × F | p.2 ^ 2 = p.1 * (p.1 - 1) * (p.1 - c ^ 2)} := by
    refine Nat.card_congr ?_
    refine ⟨fun ⟨p, hp⟩ => ⟨(e.symm p.1, e.symm p.2), ?_⟩,
      fun ⟨p, hp⟩ => ⟨(e p.1, e p.2), ?_⟩, ?_, ?_⟩
    · apply e.injective
      simpa [map_sub, map_mul, map_pow, map_one] using hp
    · simpa [map_sub, map_mul, map_pow, map_one] using congrArg e hp
    · intro ⟨p, hp⟩
      ext <;> simp
    · intro ⟨p, hp⟩
      ext <;> simp
  rw [hcard, hpts]

private lemma cOmega_tail_zero {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (f : F → F) (c : F) (q : ℕ) (hq : Fintype.card F = q)
    (h0 : (Audit.A3774.cOmega f c 0 : ℚ) =
      (q : ℚ) - ((Audit.A3774.cOmega f c 1 : ℚ) + (Audit.A3774.cOmega f c 2 : ℚ) +
        (Audit.A3774.cOmega f c 3 : ℚ) + (Audit.A3774.cOmega f c 4 : ℚ))) :
    ∀ i : ℕ, 4 < i → Audit.A3774.cOmega f c i = 0 := by
  have hbound : ∀ b : F, Audit.A3774.cDDT f c 1 b ≤ Fintype.card F := by
    intro b
    unfold Audit.A3774.cDDT
    exact (Finset.card_filter_le _ _).trans (by simp)
  let N := max 5 (Fintype.card F + 1)
  have hsum_all : ∑ i ∈ Finset.range N, Audit.A3774.cOmega f c i = q := by
    rw [← hq]
    have huniv : (Finset.univ : Finset F).card = Fintype.card F := Finset.card_univ
    rw [← huniv]
    symm
    refine Finset.card_eq_sum_card_fiberwise (f := fun b : F => Audit.A3774.cDDT f c 1 b) ?_
    intro b _
    rw [Finset.mem_coe, Finset.mem_range]
    exact lt_of_le_of_lt (hbound b) (lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _))
  have h5le : 5 ≤ N := le_max_left _ _
  have hsplit : ∑ i ∈ Finset.range N, Audit.A3774.cOmega f c i =
      ∑ i ∈ Finset.range 5, Audit.A3774.cOmega f c i +
      ∑ i ∈ Finset.Ico 5 N, Audit.A3774.cOmega f c i := by
    rw [← Finset.sum_range_add_sum_Ico _ h5le]
  have hfirst5 : ∑ i ∈ Finset.range 5, Audit.A3774.cOmega f c i = q := by
    have hqrat : (∑ i ∈ Finset.range 5, Audit.A3774.cOmega f c i : ℚ) = (q : ℚ) := by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
      linarith
    exact_mod_cast hqrat
  have htail_sum : ∑ i ∈ Finset.Ico 5 N, Audit.A3774.cOmega f c i = 0 := by
    omega
  intro i hi
  by_cases hiN : i < N
  · exact Finset.sum_eq_zero_iff.mp htail_sum i (Finset.mem_Ico.mpr ⟨hi, hiN⟩)
  · unfold Audit.A3774.cOmega
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro b _ hb
    have := hbound b
    have : N ≤ i := not_lt.mp hiN
    have : Fintype.card F + 1 ≤ N := le_max_right _ _
    omega

theorem solution : Audit.A3774.claim_6 ↔ Audit.A3774s6.claim_1 := by
  constructor
  · intro h p n hp hpodd hn K _ _ hK c hc0 hc1 hcn1 hm1 h1mc h1pc
    classical
    let F : Type := Carrier (Fintype.card K)
    let e : F ≃ K := (carrierEquivFin (Fintype.card K)).trans (Fintype.equivFin K).symm
    letI : Field F := e.field
    let eRing : F ≃+* K := e.ringEquiv
    have hFcard : Fintype.card F = p ^ n := by
      rw [Fintype.card_congr (carrierEquivFin (Fintype.card K)), Fintype.card_fin, hK]
    have hp2 : p ≠ 2 := by
      intro h2
      subst h2
      exact absurd hpodd (by decide)
    let cF : F := eRing.symm c
    have hcF : eRing cF = c := eRing.apply_symm_apply c
    have hcF0 : cF ≠ 0 := by
      intro h0
      exact hc0 (by rw [← hcF, h0, map_zero])
    have hcF1 : cF ≠ 1 := by
      intro h1
      exact hc1 (by rw [← hcF, h1, map_one])
    have hcFn1 : cF ≠ -1 := by
      intro hn1
      exact hcn1 (by rw [← hcF, hn1, map_neg, map_one])
    have hm1F : quadraticChar F (-1) = 1 := by
      have := ringEquiv_quadraticChar eRing (-1)
      rw [map_neg, map_one, ← etaQ_eq_quadraticChar (-1 : K), hm1] at this
      exact this.symm
    have h1mcF : quadraticChar F (1 - cF) = -1 := by
      have := ringEquiv_quadraticChar eRing (1 - cF)
      rw [map_sub, map_one, hcF, ← etaQ_eq_quadraticChar (1 - c), h1mc] at this
      exact this.symm
    have h1pcF : quadraticChar F (1 + cF) = 1 := by
      have := ringEquiv_quadraticChar eRing (1 + cF)
      rw [map_add, map_one, hcF, ← etaQ_eq_quadraticChar (1 + c), h1pc] at this
      exact this.symm
    have hres := h p n hp hp2 hn F hFcard cF hcF0 hcF1 hcFn1 hm1F h1mcF h1pcF
    have hqc2 : quadraticChar F 2 = Audit.A3774s6.etaQ (2 : K) := by
      rw [etaQ_eq_quadraticChar, ← ringEquiv_quadraticChar eRing 2]
      simp [map_ofNat]
    have hqcC : quadraticChar F cF = Audit.A3774s6.etaQ c := by
      rw [etaQ_eq_quadraticChar, ← ringEquiv_quadraticChar eRing cF, hcF]
    have htr : Audit.A3774.ecTrace cF = Audit.A3774s6.frobTrace c := by
      rw [← frobTrace_eq_ecTrace, ← ringEquiv_frobTrace eRing cF, hcF]
    have hw : ∀ i : ℕ, Audit.A3774s6.cOmegaFn ((p ^ n + 1) / 2) c i =
        Audit.A3774.cOmega (fun x : F => x ^ ((p ^ n + 1) / 2)) cF i := by
      intro i
      rw [← cOmegaFn_eq_cOmega, ← ringEquiv_cOmegaFn eRing _ cF i, hcF]
    rcases hres with ⟨h1, h2, h3, h4, h0, _⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp only [hw, hqc2, hqcC, htr] at h1 ⊢
      linarith
    · simp only [hw, htr] at h2 ⊢
      linarith
    · simp only [hw, hqc2, hqcC] at h3 ⊢
      exact h3
    · simp only [hw, hqc2, hqcC, htr] at h4 ⊢
      linarith
    · simp only [hw] at h0 ⊢
      exact h0
  · intro h p n hp hp2 hn F _ _ _ hF c hc0 hc1 hcn1 hm1 h1mc h1pc
    have hpodd : Odd p := hp.odd_of_ne_two hp2
    let K := ULift F
    have hK : Fintype.card K = p ^ n := by
      rw [Fintype.card_ulift, hF]
    let eRing : F ≃+* K := ULift.ringEquiv.symm
    let cK : K := eRing c
    have hcK0 : cK ≠ 0 := by
      intro h0
      rw [← map_zero eRing] at h0; exact hc0 (eRing.injective h0)
    have hcK1 : cK ≠ 1 := by
      intro h1
      rw [← map_one eRing] at h1; exact hc1 (eRing.injective h1)
    have hcKn1 : cK ≠ -1 := by
      intro hn1
      exact hcn1 (eRing.injective (by simpa using hn1))
    have hm1K : Audit.A3774s6.etaQ (-1 : K) = 1 := by
      rw [etaQ_eq_quadraticChar, ← map_one eRing, ← map_neg eRing,
        ringEquiv_quadraticChar eRing, hm1]
    have h1mcK : Audit.A3774s6.etaQ (1 - cK) = -1 := by
      rw [etaQ_eq_quadraticChar, ← map_one eRing, ← map_sub eRing,
        ringEquiv_quadraticChar eRing, h1mc]
    have h1pcK : Audit.A3774s6.etaQ (1 + cK) = 1 := by
      rw [etaQ_eq_quadraticChar, ← map_one eRing, ← map_add eRing,
        ringEquiv_quadraticChar eRing, h1pc]
    have hres := h p n hp hpodd hn K hK cK hcK0 hcK1 hcKn1 hm1K h1mcK h1pcK
    have hqc2 : Audit.A3774s6.etaQ (2 : K) = quadraticChar F 2 := by
      rw [etaQ_eq_quadraticChar]
      have : (2 : K) = eRing 2 := by simp [map_ofNat]
      rw [this, ringEquiv_quadraticChar]
    have hqcC : Audit.A3774s6.etaQ cK = quadraticChar F c := by
      rw [etaQ_eq_quadraticChar, ringEquiv_quadraticChar]
    have htr : Audit.A3774s6.frobTrace cK = Audit.A3774.ecTrace c := by
      rw [ringEquiv_frobTrace, frobTrace_eq_ecTrace]
    have hw : ∀ i : ℕ, Audit.A3774s6.cOmegaFn ((p ^ n + 1) / 2) cK i =
        Audit.A3774.cOmega (fun x : F => x ^ ((p ^ n + 1) / 2)) c i := by
      intro i
      rw [ringEquiv_cOmegaFn, cOmegaFn_eq_cOmega]
    rcases hres with ⟨h1, h2, h3, h4, h0⟩
    have h0' : (Audit.A3774.cOmega (fun x : F => x ^ ((p ^ n + 1) / 2)) c 0 : ℚ) =
        (p : ℚ) ^ n -
          ((Audit.A3774.cOmega (fun x : F => x ^ ((p ^ n + 1) / 2)) c 1 : ℚ) +
           (Audit.A3774.cOmega (fun x : F => x ^ ((p ^ n + 1) / 2)) c 2 : ℚ) +
           (Audit.A3774.cOmega (fun x : F => x ^ ((p ^ n + 1) / 2)) c 3 : ℚ) +
           (Audit.A3774.cOmega (fun x : F => x ^ ((p ^ n + 1) / 2)) c 4 : ℚ)) := by
      simpa only [hw] using h0
    refine ⟨?_, ?_, ?_, ?_, h0', cOmega_tail_zero _ c (p ^ n) hF (by push_cast; exact h0')⟩
    · simp only [hw, hqc2, hqcC, htr] at h1
      linarith
    · simp only [hw, htr] at h2
      linarith
    · simp only [hw, hqc2, hqcC] at h3
      exact h3
    · simp only [hw, hqc2, hqcC, htr] at h4
      linarith

end Sub.S3774s6
