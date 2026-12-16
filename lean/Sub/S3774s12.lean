import Mathlib
import Audit.A3774
import Audit.A3774s12

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3774s12

private lemma set_ncard_filter {K : Type*} [Fintype K] (p : K → Prop) [DecidablePred p] :
    Set.ncard {x : K | p x} = (Finset.univ.filter p).card := by
  rw [Set.ncard_eq_toFinset_card']
  congr 1
  ext x
  simp

private lemma cOmega_eq {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (d : ℕ) (c : F) (i : ℕ) :
    Audit.A3774.cOmega (fun x : F => x ^ d) c i = Audit.A3774s12.cOmega d c i := by
  unfold Audit.A3774.cOmega Audit.A3774.cDDT Audit.A3774s12.cOmega Audit.A3774s12.cDDTEntry
  have h_inner : ∀ b : F,
      (Finset.univ.filter (fun x : F => (x + 1) ^ d - c * x ^ d = b)).card =
      Set.ncard {x : F | (x + 1) ^ d - c * x ^ d = b} := fun b =>
    (set_ncard_filter (fun x : F => (x + 1) ^ d - c * x ^ d = b)).symm
  simp_rw [← h_inner]
  exact (set_ncard_filter (fun b : F =>
    (Finset.univ.filter (fun x : F => (x + 1) ^ d - c * x ^ d = b)).card = i)).symm

private lemma ecTrace_eq {F : Type} [Field F] [Fintype F] [DecidableEq F] (c : F) :
    Audit.A3774.ecTrace c = Audit.A3774s12.frobeniusTrace c := by
  unfold Audit.A3774.ecTrace Audit.A3774s12.frobeniusTrace Audit.A3774s12.curveCard
  rw [set_ncard_filter]
  push_cast
  rfl

private lemma quadraticChar_eq_etaq {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (a : F) :
    (quadraticChar F a : ℤ) = Audit.A3774s12.ηq a := by
  classical
  unfold Audit.A3774s12.ηq
  by_cases ha : a = 0
  · subst ha
    simp [quadraticChar_zero]
  · simp only [ha, ↓reduceIte]
    by_cases hsq : IsSquare a
    · simp only [hsq, ↓reduceIte]
      exact (quadraticChar_one_iff_isSquare ha).mpr hsq
    · simp only [hsq, ↓reduceIte]
      exact quadraticChar_neg_one_iff_not_isSquare.mpr hsq

private lemma cOmega_ringEquiv {K F : Type*} [Field K] [Fintype K] [Field F] [Fintype F]
    (e : K ≃+* F) (d : ℕ) (c : K) (i : ℕ) :
    Audit.A3774s12.cOmega d (e c) i = Audit.A3774s12.cOmega d c i := by
  classical
  unfold Audit.A3774s12.cOmega
  have hinner : ∀ x : K, Audit.A3774s12.cDDTEntry d (e c) (e x) = Audit.A3774s12.cDDTEntry d c x := by
    intro x
    unfold Audit.A3774s12.cDDTEntry
    refine Set.ncard_congr (fun y _ => e.symm y) ?_ ?_ ?_
    · intro y hy
      simp only [Set.mem_setOf_eq] at hy ⊢
      have := congr_arg e.symm hy
      simpa using this
    · intro y1 y2 _ _ h
      exact e.symm.injective h
    · intro z hz
      refine ⟨e z, ?_, e.symm_apply_apply z⟩
      simp only [Set.mem_setOf_eq] at hz ⊢
      have := congr_arg e hz
      simpa using this
  refine Set.ncard_congr (fun b _ => e.symm b) ?_ ?_ ?_
  · intro b hb
    simp only [Set.mem_setOf_eq] at hb ⊢
    rw [← hinner (e.symm b), e.apply_symm_apply]
    exact hb
  · intro b1 b2 _ _ h
    exact e.symm.injective h
  · intro y hy
    refine ⟨e y, ?_, e.symm_apply_apply y⟩
    simp only [Set.mem_setOf_eq] at hy ⊢
    rw [hinner]
    exact hy

private lemma frobeniusTrace_ringEquiv {K F : Type*} [Field K] [Fintype K] [Field F] [Fintype F]
    (e : K ≃+* F) (c : K) :
    Audit.A3774s12.frobeniusTrace (e c) = Audit.A3774s12.frobeniusTrace c := by
  classical
  unfold Audit.A3774s12.frobeniusTrace Audit.A3774s12.curveCard
  have hcard : Fintype.card F = Fintype.card K := Fintype.card_congr e.toEquiv.symm
  have hcurve : Set.ncard {xy : F × F | xy.2 ^ 2 = xy.1 * (xy.1 - 1) * (xy.1 - (e c) ^ 2)} =
      Set.ncard {xy : K × K | xy.2 ^ 2 = xy.1 * (xy.1 - 1) * (xy.1 - c ^ 2)} := by
    refine Set.ncard_congr (fun xy _ => (e.symm xy.1, e.symm xy.2)) ?_ ?_ ?_
    · intro xy hxy
      simp only [Set.mem_setOf_eq] at hxy ⊢
      have := congr_arg e.symm hxy
      simpa using this
    · intro xy1 xy2 _ _ h
      ext
      · exact e.symm.injective (congr_arg Prod.fst h)
      · exact e.symm.injective (congr_arg Prod.snd h)
    · intro xy hxy
      refine ⟨(e xy.1, e xy.2), ?_, by simp⟩
      simp only [Set.mem_setOf_eq] at hxy ⊢
      have := congr_arg e hxy
      simpa using this
  rw [hcard, hcurve]

private lemma etaq_ringEquiv {K F : Type*} [CommRing K] [CommRing F]
    (e : K ≃+* F) (a : K) :
    Audit.A3774s12.ηq (e a) = Audit.A3774s12.ηq a := by
  classical
  unfold Audit.A3774s12.ηq
  have h0 : e a = 0 ↔ a = 0 := e.map_eq_zero_iff
  have hsq : IsSquare (e a) ↔ IsSquare a := by
    constructor
    · rintro ⟨r, hr⟩
      refine ⟨e.symm r, e.injective ?_⟩
      simpa [map_mul] using hr
    · rintro ⟨r, hr⟩
      refine ⟨e r, ?_⟩
      simpa [map_mul] using congr_arg e hr
  simp [h0, hsq]

theorem solution : Audit.A3774.claim_12 ↔ Audit.A3774s12.claim_1 := by
  constructor
  · intro h p n K _ _ hp hodd hn hcard c hc0 hc1 hcn1 hm1 h1mc h1pc
    classical
    let e0 : K ≃ Shrink.{0} K := equivShrink.{0} K
    letI : DecidableEq K := Classical.decEq K
    letI : DecidableEq (Shrink.{0} K) := Classical.decEq _
    letI : Field (Shrink.{0} K) := e0.symm.field
    letI : Fintype (Shrink.{0} K) := Fintype.ofEquiv K e0
    let e : K ≃+* Shrink.{0} K :=
      { toEquiv := e0
        map_mul' := fun x y => show e0 (x * y) = e0 (e0.symm (e0 x) * e0.symm (e0 y)) by simp
        map_add' := fun x y => show e0 (x + y) = e0 (e0.symm (e0 x) + e0.symm (e0 y)) by simp }
    have hcard' : Fintype.card (Shrink.{0} K) = p ^ n := by
      rw [← hcard]
      exact Fintype.card_congr e0.symm
    have hp2 : p ≠ 2 := fun h2 => by subst h2; exact absurd hodd (by decide)
    have hres := h p n hp hp2 hn (Shrink.{0} K) hcard' (e c)
      (by simpa [e.map_eq_zero_iff] using hc0)
      (by simpa [e.map_eq_one_iff] using hc1)
      (by intro h'; apply hcn1; exact e.injective (by simpa using h'))
      (by rw [quadraticChar_eq_etaq, show (-1 : Shrink.{0} K) = e (-1) by simp, etaq_ringEquiv]; exact hm1)
      (by rw [quadraticChar_eq_etaq, show (-1 : Shrink.{0} K) = e (-1) by simp, etaq_ringEquiv]; exact hm1)
      (by rw [quadraticChar_eq_etaq, show (1 - e c) = e (1 - c) by simp, etaq_ringEquiv]; exact h1mc)
      (by rw [quadraticChar_eq_etaq, show (1 + e c) = e (1 + c) by simp, etaq_ringEquiv]; exact h1pc)
    rcases hres with ⟨h0, h1, h2⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [cOmega_eq, cOmega_ringEquiv] at h0
      rw [ecTrace_eq, frobeniusTrace_ringEquiv] at h0
      rw [quadraticChar_eq_etaq, (map_ofNat e 2).symm, etaq_ringEquiv] at h0
      exact h0
    · rw [cOmega_eq, cOmega_ringEquiv] at h1
      rw [ecTrace_eq, frobeniusTrace_ringEquiv] at h1
      exact h1
    · rw [cOmega_eq, cOmega_ringEquiv] at h2
      rw [ecTrace_eq, frobeniusTrace_ringEquiv] at h2
      rw [quadraticChar_eq_etaq, (map_ofNat e 2).symm, etaq_ringEquiv] at h2
      exact h2
  · intro h p n hp hp2 hn F _ _ _ hcard c hc0 hc1 hcn1 hm1 _ h1mc h1pc
    have hodd : Odd p := hp.odd_of_ne_two hp2
    let e : F ≃+* ULift F := ULift.ringEquiv.symm
    have hcard' : Fintype.card (ULift F) = p ^ n := by
      rw [← hcard]
      exact Fintype.card_congr e.toEquiv.symm
    have hres := h p n (ULift F) hp hodd hn hcard' (e c)
      (by intro h'; exact hc0 (e.map_eq_zero_iff.mp h'))
      (by intro h'; exact hc1 (e.map_eq_one_iff.mp h'))
      (by intro h'; apply hcn1; exact e.injective (by simpa using h'))
      (by rw [show (-1 : ULift F) = e (-1) by simp, etaq_ringEquiv, ← quadraticChar_eq_etaq]; exact hm1)
      (by rw [show (1 - e c) = e (1 - c) by simp, etaq_ringEquiv, ← quadraticChar_eq_etaq]; exact h1mc)
      (by rw [show (1 + e c) = e (1 + c) by simp, etaq_ringEquiv, ← quadraticChar_eq_etaq]; exact h1pc)
    rcases hres with ⟨h0, h1, h2⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [cOmega_ringEquiv, ← cOmega_eq, frobeniusTrace_ringEquiv, ← ecTrace_eq,
          ← map_ofNat e 2, etaq_ringEquiv, ← quadraticChar_eq_etaq] at h0
      exact h0
    · rw [cOmega_ringEquiv, ← cOmega_eq, frobeniusTrace_ringEquiv, ← ecTrace_eq] at h1
      exact h1
    · rw [cOmega_ringEquiv, ← cOmega_eq, frobeniusTrace_ringEquiv, ← ecTrace_eq,
          ← map_ofNat e 2, etaq_ringEquiv, ← quadraticChar_eq_etaq] at h2
      exact h2

end Sub.S3774s12
