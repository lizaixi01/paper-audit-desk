import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3008s2

noncomputable def trigEval (n : ℕ) (a : ℕ → ℝ) (φ : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), a k * Real.cos (k * φ)

noncomputable def PnSet (n : ℕ) : Set (ℕ → ℝ) :=
  {a | (∀ k, k ≤ n → 0 ≤ a k) ∧ a 0 < a 1 ∧ (∀ φ : ℝ, 0 ≤ trigEval n a φ) ∧ ∀ k, n < k → a k = 0}

noncomputable def landauObjective (n : ℕ) (a : ℕ → ℝ) : ℝ :=
  (trigEval n a 0 - a 0) / (Real.sqrt (a 1) - Real.sqrt (a 0)) ^ 2

noncomputable def VnSeq (n : ℕ) : ℝ :=
  sInf ((fun a => landauObjective n a) '' PnSet n)

noncomputable def Vbig : ℝ :=
  Filter.limUnder Filter.atTop VnSeq

def claim_1 : Prop :=
  34.468305 < Vbig ∧ Vbig < 34.4889920009

end Audit.A3008s2
