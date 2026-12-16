import Mathlib
import Audit.A3774
import Audit.A3774s11

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3774s11

private lemma charP_of_card_prime_pow {F : Type} [Field F] [Fintype F]
    {p n : ℕ} (hp : Nat.Prime p) (hcard : Fintype.card F = p ^ n) : CharP F p := by
  have hcast : ((Fintype.card F : ℕ) : F) = 0 := by
    rw [← nsmul_one]
    exact card_nsmul_eq_zero
  rw [hcard, Nat.cast_pow] at hcast
  have hp0 : (p : F) = 0 := eq_zero_of_pow_eq_zero hcast
  exact (CharP.charP_iff_prime_eq_zero hp).mpr hp0

private lemma etaQuad_eq_quadraticChar {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (a : F) : Audit.A3774s11.etaQuad a = quadraticChar F a := by
  unfold Audit.A3774s11.etaQuad
  by_cases ha : a = 0
  · subst ha; simp
  · simp only [ha, ↓reduceIte]
    by_cases hs : IsSquare a
    · simp only [hs, ↓reduceIte]
      exact ((quadraticChar_one_iff_isSquare ha).mpr hs).symm
    · simp only [hs, ↓reduceIte]
      exact (quadraticChar_neg_one_iff_not_isSquare.mpr hs).symm

private lemma ncard_filter_eq {α : Type*} [Fintype α] (P : α → Prop) [DecidablePred P] :
    Set.ncard {x : α | P x} = (Finset.univ.filter P).card := by
  have h : ({x : α | P x} : Set α) = ((Finset.univ.filter P : Finset α) : Set α) := by
    ext x; simp
  rw [h, Set.ncard_coe_finset]

theorem solution : Audit.A3774.claim_11 ↔ Audit.A3774s11.claim_1 := by
  constructor
  · intro h p n hp hpodd hn K _ _ _ hcard c hc0 hc1 hcm1 hetam1 h1mc h1pc
    classical
    have hp2 : p ≠ 2 := by
      intro h2; subst h2; exact absurd hpodd (by decide)
    have h1 := h p n hp hp2 hn K hcard c hc0 hc1 hcm1
      (by rw [← etaQuad_eq_quadraticChar]; exact hetam1)
      (by rw [← etaQuad_eq_quadraticChar]; exact hetam1)
      (by rw [← etaQuad_eq_quadraticChar]; exact h1mc)
      (by rw [← etaQuad_eq_quadraticChar]; exact h1pc)
    have homega : ∀ i : ℕ,
        Set.ncard {b : K | Set.ncard {x : K | (x + 1) ^ ((p ^ n + 1) / 2) - c * x ^ ((p ^ n + 1) / 2) = b} = i} =
        Audit.A3774.cOmega (fun x : K => x ^ ((p ^ n + 1) / 2)) c i := by
      intro i
      unfold Audit.A3774.cOmega Audit.A3774.cDDT
      rw [ncard_filter_eq]
      congr 1
      ext b
      simp [ncard_filter_eq]
    have haFrob :
        ((Set.ncard {xy : K × K | xy.2 ^ 2 = xy.1 * (xy.1 - 1) * (xy.1 - c ^ 2)} : ℤ) + 1) - ((p : ℤ) ^ n + 1) =
        Audit.A3774.ecTrace c := by
      unfold Audit.A3774.ecTrace
      rw [ncard_filter_eq]
      simp [hcard]
    simpa only [homega, haFrob] using h1
  · intro h p n hp hp2 hn F _ _ _ hcard c hc0 hc1 hcm1 hetam1 _ h1mc h1pc
    have hpodd : Odd p := hp.odd_of_ne_two hp2
    haveI : CharP F p := charP_of_card_prime_pow hp hcard
    have h1 := h p n hp hpodd hn F hcard c hc0 hc1 hcm1
      (by rw [etaQuad_eq_quadraticChar]; exact hetam1)
      (by rw [etaQuad_eq_quadraticChar]; exact h1mc)
      (by rw [etaQuad_eq_quadraticChar]; exact h1pc)
    have homega : ∀ i : ℕ,
        Set.ncard {b : F | Set.ncard {x : F | (x + 1) ^ ((p ^ n + 1) / 2) - c * x ^ ((p ^ n + 1) / 2) = b} = i} =
        Audit.A3774.cOmega (fun x : F => x ^ ((p ^ n + 1) / 2)) c i := by
      intro i
      unfold Audit.A3774.cOmega Audit.A3774.cDDT
      rw [ncard_filter_eq]
      congr 1
      ext b
      simp [ncard_filter_eq]
    have haFrob :
        ((Set.ncard {xy : F × F | xy.2 ^ 2 = xy.1 * (xy.1 - 1) * (xy.1 - c ^ 2)} : ℤ) + 1) - ((p : ℤ) ^ n + 1) =
        Audit.A3774.ecTrace c := by
      unfold Audit.A3774.ecTrace
      rw [ncard_filter_eq]
      simp [hcard]
    simpa only [homega, haFrob] using h1

end Sub.S3774s11
