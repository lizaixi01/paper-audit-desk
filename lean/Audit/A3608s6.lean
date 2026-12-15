import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3608s6

open Filter Topology

noncomputable def RuDef (s q : ℝ) : ℝ :=
  q * (1 - s / q)

noncomputable def pVal (n s q : ℝ) : ℝ :=
  (s - q / n) / (q - q / n)

noncomputable def RcDef (n : ℕ) (s q : ℝ) : ℝ :=
  let p := pVal (n : ℝ) s q
  q / ((n : ℝ) * p) ^ 2 * ((1 - p) ^ (n + 1) + ((n : ℝ) - 1) * p * (1 - p) - (1 - p) ^ 2)

def claim_1 : Prop :=
  ∀ (nseq sseq qseq : ℕ → ℕ) (c : ℝ),
    (∀ k, 0 < nseq k) →
    (∀ k, (qseq k : ℝ) / (nseq k : ℝ) ≤ (sseq k : ℝ)) →
    (∀ k, (sseq k : ℝ) ≤ (qseq k : ℝ)) →
    Tendsto (fun k => (nseq k : ℝ)) atTop atTop →
    Tendsto (fun k => (sseq k : ℝ)) atTop atTop →
    Tendsto (fun k => (qseq k : ℝ)) atTop atTop →
    Tendsto (fun k => (sseq k : ℝ) / (qseq k : ℝ)) atTop (𝓝 c) →
    0 < c →
    Tendsto (fun k => (nseq k : ℝ) / (qseq k : ℝ)) atTop (𝓝 0) →
    Tendsto (fun k => RcDef (nseq k) (sseq k : ℝ) (qseq k : ℝ) /
      ((qseq k : ℝ) * (1 - (sseq k : ℝ) / (qseq k : ℝ)) /
      ((nseq k : ℝ) * (sseq k : ℝ) / (qseq k : ℝ)))) atTop (𝓝 1) ∧
    Tendsto (fun k => RcDef (nseq k) (sseq k : ℝ) (qseq k : ℝ) /
      (RuDef (sseq k : ℝ) (qseq k : ℝ) /
      ((nseq k : ℝ) * (sseq k : ℝ) / (qseq k : ℝ)))) atTop (𝓝 1) ∧
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧
      ∀ᶠ k in atTop, a * (nseq k : ℝ) ≤
        RuDef (sseq k : ℝ) (qseq k : ℝ) / RcDef (nseq k) (sseq k : ℝ) (qseq k : ℝ) ∧
        RuDef (sseq k : ℝ) (qseq k : ℝ) / RcDef (nseq k) (sseq k : ℝ) (qseq k : ℝ) ≤
        b * (nseq k : ℝ)

end Audit.A3608s6
