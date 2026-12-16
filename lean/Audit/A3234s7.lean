import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3234s7

noncomputable def betaFN (lam : ℝ) (t : ℕ) : ℝ := 1 + (t : ℝ) * lam

noncomputable def betaFR (lam : ℝ) (t : ℝ) : ℝ := 1 + t * lam

noncomputable def mKdd (t : ℕ) (lam : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (t + 1), ((t.choose k : ℝ) ^ 2 * (Nat.factorial k : ℝ)) * lam ^ k

noncomputable def alphaMKdd (d : ℕ) (lam : ℝ) : ℝ :=
  (∑ k ∈ Finset.range (d + 1),
      (k : ℝ) * ((d.choose k : ℝ) ^ 2 * (Nat.factorial k : ℝ)) * lam ^ k)
    / ((d : ℝ) ^ 2 * mKdd d lam)

noncomputable def lamStep (d : ℕ) (lam : ℝ) (i : ℝ) (Li Li1 : ℝ) : ℝ :=
  ((d : ℝ) - 1) / (i ^ 2 * lam) *
    (Li * (((d : ℝ) - 1 - i + i ^ 2 * lam) / ((d : ℝ) - 1))
      - Li1 * (((d : ℝ) - 1 - i) / ((d : ℝ) - 1))
      - alphaMKdd d lam * betaFR lam i * (betaFR lam i + i * lam / ((d : ℝ) - 1))
      + i * lam * betaFR lam i / ((d : ℝ) - 1))

noncomputable def lamSeq (d : ℕ) (lam : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => (lam + ((d : ℝ) - 1) * lam ^ 2
        - alphaMKdd d lam * betaFN lam (d - 1) * betaFN lam d) / (((d : ℝ) - 1) * lam)
  | (k + 2) => lamStep d lam ((d : ℝ) - 2 - (k : ℝ)) (lamSeq d lam (k + 1)) (lamSeq d lam k)

noncomputable def lamVal (d : ℕ) (lam : ℝ) (t : ℕ) : ℝ :=
  if t ≤ d - 1 then lamSeq d lam (d - 1 - t) else 0

noncomputable def fD (d : ℕ) (lam : ℝ) (t : ℕ) : ℝ :=
  (t : ℝ) * (lam * (1 - (d : ℝ) * alphaMKdd d lam) + lamVal d lam t - lamVal d lam (t - 1))

def claim_1 : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ lam : ℝ, 0 < lam →
    StrictMonoOn (fD d lam) (Set.Icc (1 : ℕ) (d - 1))

end Audit.A3234s7
