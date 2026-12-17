import Mathlib
import Audit.A4062
import Audit.A4062s6

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S6298

lemma eta_eq_quadChar {K : Type} [Field K] [Fintype K] [DecidableEq K] (x : K) :
    Audit.A4062.eta x = Audit.A4062s6.quadChar x := by
  unfold Audit.A4062.eta Audit.A4062s6.quadChar
  by_cases hx : x = 0
  · simp [hx]
  · by_cases hsq : ∃ r : K, x = r * r
    · simp [hx, hsq, IsSquare]
    · simp [hx, hsq, IsSquare]

lemma cOmega_eq {K : Type} [Field K] [Fintype K] [DecidableEq K] (c : K) (d i : ℕ) :
    Audit.A4062.cOmega c d i = Audit.A4062s6.cOmega d c i := by
  unfold Audit.A4062.cOmega Audit.A4062s6.cOmega Audit.A4062s6.cDelta
  congr 1
  ext b
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have hinner :
      (Finset.univ.filter (fun x : K => (x + 1) ^ d - c * x ^ d = b)) =
        @Finset.filter K (fun x : K => (x + 1) ^ d - c * x ^ d = b) (Classical.decPred _) Finset.univ := by
    ext x
    simp
  rw [hinner]

lemma aTrace_eq {K : Type} [Field K] [Fintype K] [DecidableEq K] (c : K) :
    Audit.A4062.aTrace c = Audit.A4062s6.aTrace c := by
  unfold Audit.A4062.aTrace Audit.A4062s6.aTrace Audit.A4062s6.ellCard
  have hset :
      (Finset.univ.filter (fun xy : K × K => xy.2 ^ 2 = xy.1 * (xy.1 - 1) * (xy.1 - c ^ 2))) =
        @Finset.filter (K × K) (fun pt : K × K => pt.2 ^ 2 = pt.1 * (pt.1 - 1) * (pt.1 - c ^ 2))
          (Classical.decPred _) Finset.univ := by
    ext pt
    simp
  rw [hset]
  push_cast
  ring

theorem solution : Audit.A4062.claim_6 ↔ Audit.A4062s6.claim_1 := by
  constructor
  · intro h p n hp hp2 hn K _ _ hcard c hc0 hc1 hcm1 hm1 h1mc h1pc
    classical
    have hodd : Odd p := hp.odd_of_ne_two hp2
    rw [← eta_eq_quadChar] at hm1 h1mc h1pc
    have hres := h p n K hp hodd hn hcard c hc0 hc1 hcm1 hm1 h1mc h1pc
    dsimp only
    simp_rw [← cOmega_eq, ← aTrace_eq, ← eta_eq_quadChar]
    exact hres
  · intro h p n K _ _ _ hp hodd hn hcard c hc0 hc1 hcm1 hm1 h1mc h1pc
    have hp2 : p ≠ 2 := by
      intro h2
      subst h2
      exact Nat.not_odd_iff_even.mpr even_two hodd
    rw [eta_eq_quadChar] at hm1 h1mc h1pc
    have hres := h p n hp hp2 hn K hcard c hc0 hc1 hcm1 hm1 h1mc h1pc
    dsimp only at hres
    simp_rw [← cOmega_eq, ← aTrace_eq, ← eta_eq_quadChar] at hres
    exact hres

end Sub.S6298
