import Mathlib
import Audit.A3774
import Audit.A3774s10

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3774s10

private lemma quadraticChar_eq_paperEta {F : Type} [Field F] [Fintype F] [DecidableEq F] (x : F) :
    quadraticChar F x = Audit.A3774s10.paperEta F x := by
  classical
  unfold Audit.A3774s10.paperEta
  split_ifs with hx hsq
  · subst hx; simp
  · exact (quadraticChar_one_iff_isSquare hx).mpr hsq
  · exact quadraticChar_neg_one_iff_not_isSquare.mpr hsq

private lemma paperEta_map {F : Type*} {K : Type*} [Field F] [Field K] (e : F ≃+* K) (x : F) :
    Audit.A3774s10.paperEta K (e x) = Audit.A3774s10.paperEta F x := by
  classical
  unfold Audit.A3774s10.paperEta
  have h0 : e x = 0 ↔ x = 0 := map_eq_zero_iff e e.injective
  have hsq : IsSquare (e x) ↔ IsSquare x := by
    constructor
    · rintro ⟨r, hr⟩
      refine ⟨e.symm r, ?_⟩
      apply e.injective
      simpa [map_mul, e.apply_symm_apply] using hr
    · rintro ⟨r, hr⟩
      exact ⟨e r, by rw [hr, map_mul]⟩
  simp only [h0, hsq]

private lemma ncard_eq_filter_card {α : Type*} [Fintype α] (p : α → Prop) [DecidablePred p] :
    Set.ncard {x : α | p x} = (Finset.univ.filter p).card := by
  classical
  rw [Set.ncard_eq_toFinset_card']
  congr 1
  ext x
  simp

private lemma cDDT_map {F : Type} {K : Type*}
    [Field F] [Fintype F] [DecidableEq F] [Field K] [Fintype K]
    (e : F ≃+* K) (d : ℕ) (c b : F) :
    Audit.A3774.cDDT (fun x : F => x ^ d) c 1 b =
      Set.ncard {x : K | (x + 1) ^ d - (e c) * x ^ d = e b} := by
  classical
  unfold Audit.A3774.cDDT
  rw [ncard_eq_filter_card]
  refine Finset.card_nbij' (fun x => e x) (fun y => e.symm y) ?_ ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    have := congrArg e hx
    simpa [map_sub, map_mul, map_pow, map_add, map_one] using this
  · intro y hy
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    have := congrArg e.symm hy
    simpa [map_sub, map_mul, map_pow, map_add, map_one, e.symm_apply_apply] using this
  · intro x _; exact e.symm_apply_apply x
  · intro y _; exact e.apply_symm_apply y

private lemma cOmega_eq_paperOmega {F : Type} {K : Type*}
    [Field F] [Fintype F] [DecidableEq F] [Field K] [Fintype K]
    (e : F ≃+* K) (d : ℕ) (c : F) (i : ℕ) :
    Audit.A3774.cOmega (fun x : F => x ^ d) c i = Audit.A3774s10.paperOmega K d (e c) i := by
  classical
  unfold Audit.A3774.cOmega Audit.A3774s10.paperOmega
  rw [ncard_eq_filter_card]
  refine Finset.card_nbij' (fun b => e b) (fun b' => e.symm b') ?_ ?_ ?_ ?_
  · intro b hb
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
    rw [← cDDT_map e d c b]
    exact hb
  · intro b' hb'
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hb' ⊢
    rw [cDDT_map e d c (e.symm b'), e.apply_symm_apply]
    exact hb'
  · intro b _; exact e.symm_apply_apply b
  · intro b' _; exact e.apply_symm_apply b'

private lemma ecTrace_eq_paperFrobeniusTrace {F : Type} {K : Type*}
    [Field F] [Fintype F] [DecidableEq F] [Field K] [Fintype K]
    (e : F ≃+* K) (c : F) :
    Audit.A3774.ecTrace c = Audit.A3774s10.paperFrobeniusTrace K (e c) := by
  classical
  unfold Audit.A3774.ecTrace Audit.A3774s10.paperFrobeniusTrace
  rw [ncard_eq_filter_card, Fintype.card_congr e.toEquiv]
  have hcard :
      (Finset.univ.filter (fun xy : F × F => xy.2 ^ 2 = xy.1 * (xy.1 - 1) * (xy.1 - c ^ 2))).card =
      (Finset.univ.filter (fun xy : K × K => xy.2 ^ 2 = xy.1 * (xy.1 - 1) * (xy.1 - (e c) ^ 2))).card := by
    refine Finset.card_nbij' (fun xy => (e xy.1, e xy.2)) (fun xy => (e.symm xy.1, e.symm xy.2)) ?_ ?_ ?_ ?_
    · intro xy hxy
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hxy ⊢
      have := congrArg e hxy
      simpa [map_mul, map_sub, map_pow, map_one] using this
    · intro xy hxy
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hxy ⊢
      have := congrArg e.symm hxy
      simpa [map_mul, map_sub, map_pow, map_one, e.symm_apply_apply] using this
    · intro xy _; ext <;> exact e.symm_apply_apply _
    · intro xy _; ext <;> exact e.apply_symm_apply _
  rw [hcard]

theorem solution : Audit.A3774.claim_10 ↔ Audit.A3774s10.claim_1 := by
  constructor
  · intro h p n hp hodd hn K _ _ hcard c hc0 hc1 hcm1 hm1 hc2
    have hp2 : p ≠ 2 := by
      intro h2
      subst h2
      exact absurd hodd (by decide)
    letI : DecidableEq K := Classical.decEq K
    haveI : Small.{0} K := ⟨Fin (Fintype.card K), ⟨Fintype.equivFin K⟩⟩
    let F := Shrink.{0} K
    letI : DecidableEq F := Classical.decEq F
    let e : F ≃+* K := Shrink.ringEquiv K
    have hcardF : Fintype.card F = p ^ n := by
      rw [Fintype.card_congr e.toEquiv, hcard]
    let cF : F := e.symm c
    have hcF : e cF = c := e.apply_symm_apply c
    have hcF0 : cF ≠ 0 := by
      intro h0
      apply hc0
      rw [← hcF, h0, map_zero]
    have hcF1 : cF ≠ 1 := by
      intro h1
      apply hc1
      rw [← hcF, h1, map_one]
    have hcFm1 : cF ≠ -1 := by
      intro hm
      apply hcm1
      rw [← hcF, hm, map_neg, map_one]
    have hm1F : quadraticChar F (-1) = -1 := by
      rw [quadraticChar_eq_paperEta, ← paperEta_map e (-1)]
      simpa [map_neg, map_one] using hm1
    have hc2F : quadraticChar F (1 - cF ^ 2) = 1 := by
      rw [quadraticChar_eq_paperEta, ← paperEta_map e (1 - cF ^ 2)]
      simpa [map_sub, map_one, map_pow, hcF] using hc2
    have res := h p n hp hp2 hn F hcardF cF hcF0 hcF1 hcFm1 hm1F hm1F hc2F
    rw [cOmega_eq_paperOmega e ((p ^ n + 1) / 2) cF 0,
        cOmega_eq_paperOmega e ((p ^ n + 1) / 2) cF 1,
        cOmega_eq_paperOmega e ((p ^ n + 1) / 2) cF 2,
        ecTrace_eq_paperFrobeniusTrace e cF, hcF] at res
    simpa [Nat.cast_pow] using res
  · intro h p n hp hp2 hn F _ _ _ hcard c hc0 hc1 hcm1 hm1 _ hc2
    have hodd : Odd p := by
      rcases hp.eq_two_or_odd with rfl | hmod
      · exact absurd rfl hp2
      · exact Nat.odd_iff.mpr hmod
    let e : F ≃+* ULift F := ULift.ringEquiv.symm
    have hcardU : Fintype.card (ULift F) = p ^ n := by
      rw [← Fintype.card_congr e.toEquiv, hcard]
    have hm1' : Audit.A3774s10.paperEta (ULift F) (-1) = -1 := by
      have : (-1 : ULift F) = e (-1) := by simp
      rw [this, paperEta_map e (-1), ← quadraticChar_eq_paperEta]
      exact hm1
    have hc2' : Audit.A3774s10.paperEta (ULift F) (1 - (e c) ^ 2) = 1 := by
      have : (1 - (e c) ^ 2 : ULift F) = e (1 - c ^ 2) := by
        simp [map_sub, map_one, map_pow]
      rw [this, paperEta_map e (1 - c ^ 2), ← quadraticChar_eq_paperEta]
      exact hc2
    have hc0' : e c ≠ 0 := fun h0 => hc0 (e.injective (by simpa using h0))
    have hc1' : e c ≠ 1 := fun h1 => hc1 (e.injective (by simpa using h1))
    have hcm1' : e c ≠ -1 := fun hm => hcm1 (e.injective (by simpa using hm))
    have res := h p n hp hodd hn (ULift F) hcardU (e c) hc0' hc1' hcm1' hm1' hc2'
    rw [← cOmega_eq_paperOmega e ((p ^ n + 1) / 2) c 0,
        ← cOmega_eq_paperOmega e ((p ^ n + 1) / 2) c 1,
        ← cOmega_eq_paperOmega e ((p ^ n + 1) / 2) c 2,
        ← ecTrace_eq_paperFrobeniusTrace e c] at res
    simpa [Nat.cast_pow] using res

end Sub.S3774s10
