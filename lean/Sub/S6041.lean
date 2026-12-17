import Mathlib
import Audit.A4021
import Audit.A4021s7

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S6041

open scoped Classical

theorem solution : Audit.A4021.claim_7 ↔ Audit.A4021s7.claim_1 := by
  refine Iff.intro ?_ ?_
  · intro h
    exact fun l h0 h1 s hdom hne => by
      have hd : Audit.A4021.diffDomain l s := by
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · intro k
          exact (hdom k).1
        · intro k hk
          apply (hdom k).2
          calc s = Audit.A4021.param l + (k : ℂ) := by linear_combination -hk
            _ = ((1 / l : ℝ) : ℂ) + (k : ℂ) := by simp [Audit.A4021.param]
        · simpa [Audit.A4021.param] using hne
      have hh := h l ⟨h0, h1⟩ s hd
      simpa [Audit.A4021.dgamma, Audit.A4021s7.gammaLambda, Audit.A4021.middleLine,
        Audit.A4021s7.middleLine, Audit.A4021.param, mul_assoc] using hh
  · intro h
    exact fun l hgood s hd => by
      obtain ⟨hreg, hne⟩ := hd
      obtain ⟨hregS, hregP⟩ := hreg
      have hdom : ∀ n : ℕ, s ≠ - (n : ℂ) ∧ s ≠ ((1 / l : ℝ) : ℂ) + (n : ℂ) := by
        intro n
        constructor
        · exact hregS n
        · intro hn
          apply hregP n
          calc Audit.A4021.param l - s = Audit.A4021.param l - (((1 / l : ℝ) : ℂ) + (n : ℂ)) := by rw [hn]
            _ = - (n : ℂ) := by simp [Audit.A4021.param]
      have hne2 : s ≠ ((1 / l : ℝ) : ℂ) - 1 := by
        simpa [Audit.A4021.param] using hne
      have hh := h l hgood.1 hgood.2 s hdom hne2
      simpa [Audit.A4021.dgamma, Audit.A4021s7.gammaLambda, Audit.A4021.middleLine,
        Audit.A4021s7.middleLine, Audit.A4021.param, mul_assoc] using hh

end Sub.S6041
