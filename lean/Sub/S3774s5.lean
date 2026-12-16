import Mathlib
import Audit.A3774
import Audit.A3774s5

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3774s5

private lemma ncard_setOf_eq_card_filter {α : Type*} [Fintype α] [DecidableEq α]
    (P : α → Prop) [DecidablePred P] :
    Set.ncard {x : α | P x} = (Finset.univ.filter P).card := by
  classical
  rw [Set.ncard_eq_toFinset_card']
  congr 1
  ext x
  simp

private lemma eta_eq_quadraticChar {F : Type} [Field F] [Fintype F] [DecidableEq F] (x : F) :
    Audit.A3774s5.eta x = quadraticChar F x := by
  unfold Audit.A3774s5.eta
  by_cases hx : x = 0
  · simp [hx]
  · simp only [hx, ↓reduceIte]
    by_cases hsq : IsSquare x
    · simp only [hsq, ↓reduceIte]
      exact ((quadraticChar_one_iff_isSquare hx).mpr hsq).symm
    · simp only [hsq, ↓reduceIte]
      exact (quadraticChar_neg_one_iff_not_isSquare.mpr hsq).symm

private lemma cDelta_eq_cDDT {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (f : F → F) (c a b : F) :
    Audit.A3774s5.cDelta f c a b = Audit.A3774.cDDT f c a b :=
  ncard_setOf_eq_card_filter _

private lemma cOmega_eq {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (f : F → F) (c : F) (i : ℕ) :
    Audit.A3774s5.cOmega f c i = Audit.A3774.cOmega f c i := by
  unfold Audit.A3774s5.cOmega Audit.A3774.cOmega
  rw [ncard_setOf_eq_card_filter]
  congr 1
  ext b
  simp [cDelta_eq_cDDT]

private lemma frobTrace_eq_ecTrace {F : Type} [Field F] [Fintype F] [DecidableEq F] (c : F) :
    Audit.A3774s5.frobTrace c = Audit.A3774.ecTrace c := by
  unfold Audit.A3774s5.frobTrace Audit.A3774.ecTrace
  rw [ncard_setOf_eq_card_filter]

private lemma cOmega_gt_four_eq_zero {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (f : F → F) (c : F) (hsum : Audit.A3774.cOmega f c 0 + Audit.A3774.cOmega f c 1 +
      Audit.A3774.cOmega f c 2 + Audit.A3774.cOmega f c 3 + Audit.A3774.cOmega f c 4 =
      Fintype.card F) :
    ∀ i : ℕ, 4 < i → Audit.A3774.cOmega f c i = 0 := by
  intro i hi
  let S : ℕ → Finset F := fun k => Finset.univ.filter (fun b : F => Audit.A3774.cDDT f c 1 b = k)
  have hdisj : ∀ j k : ℕ, j ≠ k → Disjoint (S j) (S k) := by
    intro j k hjk
    rw [Finset.disjoint_left]
    intro b hb1 hb2
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hb1 hb2
    exact hjk (hb1.symm.trans hb2)
  have hle : (S 0 ∪ S 1 ∪ S 2 ∪ S 3 ∪ S 4 ∪ S i).card ≤ Fintype.card F :=
    Finset.card_le_univ _
  have hcard : (S 0 ∪ S 1 ∪ S 2 ∪ S 3 ∪ S 4 ∪ S i).card =
      (S 0).card + (S 1).card + (S 2).card + (S 3).card + (S 4).card + (S i).card := by
    have hi0 : i ≠ 0 := by omega
    have hi1 : i ≠ 1 := by omega
    have hi2 : i ≠ 2 := by omega
    have hi3 : i ≠ 3 := by omega
    have hi4 : i ≠ 4 := by omega
    rw [Finset.card_union_of_disjoint]
    · rw [Finset.card_union_of_disjoint]
      · rw [Finset.card_union_of_disjoint]
        · rw [Finset.card_union_of_disjoint]
          · rw [Finset.card_union_of_disjoint (hdisj 0 1 (by omega))]
          · simp [Finset.disjoint_union_left, hdisj 0 2 (by omega), hdisj 1 2 (by omega)]
        · simp [Finset.disjoint_union_left, hdisj 0 3 (by omega), hdisj 1 3 (by omega),
            hdisj 2 3 (by omega)]
      · simp [Finset.disjoint_union_left, hdisj 0 4 (by omega), hdisj 1 4 (by omega),
          hdisj 2 4 (by omega), hdisj 3 4 (by omega)]
    · simp [Finset.disjoint_union_left, hdisj 0 i hi0.symm, hdisj 1 i hi1.symm,
        hdisj 2 i hi2.symm, hdisj 3 i hi3.symm, hdisj 4 i hi4.symm]
  rw [hcard] at hle
  change Audit.A3774.cOmega f c 0 + Audit.A3774.cOmega f c 1 + Audit.A3774.cOmega f c 2 +
    Audit.A3774.cOmega f c 3 + Audit.A3774.cOmega f c 4 + Audit.A3774.cOmega f c i ≤
    Fintype.card F at hle
  omega

theorem solution : Audit.A3774.claim_5 ↔ Audit.A3774s5.claim_1 := by
  constructor
  · intro h p n hp hpodd hn K _ _ hK c hc0 hc1 hcm1 hm1 h1mc h1pc
    classical
    have hne2 : p ≠ 2 := by
      intro h2
      subst h2
      exact absurd hpodd (by decide)
    rw [eta_eq_quadraticChar] at hm1 h1mc h1pc
    have res := h p n hp hne2 hn K hK c hc0 hc1 hcm1 hm1 h1mc h1pc
    rcases res with ⟨hω1, hω2, hω3, hω4, hω0, _⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simpa [cOmega_eq, frobTrace_eq_ecTrace, eta_eq_quadraticChar] using hω1
    · simpa [cOmega_eq, frobTrace_eq_ecTrace] using hω2
    · simpa [cOmega_eq, eta_eq_quadraticChar] using hω3
    · simpa [cOmega_eq, frobTrace_eq_ecTrace, eta_eq_quadraticChar] using hω4
    · simpa [cOmega_eq] using hω0
  · intro h p n hp hne2 hn F _ _ _ hF c hc0 hc1 hcm1 hm1 h1mc h1pc
    have hpodd : Odd p := hp.odd_of_ne_two hne2
    rw [← eta_eq_quadraticChar] at hm1 h1mc h1pc
    have res := h p n hp hpodd hn F hF c hc0 hc1 hcm1 hm1 h1mc h1pc
    rcases res with ⟨hω1, hω2, hω3, hω4, hω0⟩
    simp only [cOmega_eq, frobTrace_eq_ecTrace, eta_eq_quadraticChar] at hω1 hω2 hω3 hω4 hω0
    refine ⟨hω1, hω2, hω3, hω4, hω0, ?_⟩
    apply cOmega_gt_four_eq_zero
    have hq : (Audit.A3774.cOmega (fun x : F => x ^ ((p ^ n + 1) / 2)) c 0 +
        Audit.A3774.cOmega (fun x : F => x ^ ((p ^ n + 1) / 2)) c 1 +
        Audit.A3774.cOmega (fun x : F => x ^ ((p ^ n + 1) / 2)) c 2 +
        Audit.A3774.cOmega (fun x : F => x ^ ((p ^ n + 1) / 2)) c 3 +
        Audit.A3774.cOmega (fun x : F => x ^ ((p ^ n + 1) / 2)) c 4 : ℚ) =
        (Fintype.card F : ℚ) := by
      rw [hF, hω0]
      push_cast
      ring
    exact_mod_cast hq

end Sub.S3774s5
