import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10893s9

noncomputable def binomMass (N : Nat) (prob : Real) (k : Nat) : Real :=
  (Nat.choose N k : Real) * prob ^ k * (1 - prob) ^ (N - k)

noncomputable def concentration_f (x : { y : Real // 0 < y }) : Real :=
  (1 + x.1) * Real.log (1 + x.1) - x.1

noncomputable def binom_abs_dev_prob (N : Nat) (prob z : Real) : Real :=
  Finset.sum (Finset.range (N + 1)) (fun k : Nat =>
    if |(k : Real) - (N : Real) * prob| ≥ (N : Real) * prob * z then
      binomMass N prob k
    else
      0)

noncomputable def binom_exp_neg (N : Nat) (prob theta : Real) : Real :=
  Finset.sum (Finset.range (N + 1)) (fun k : Nat =>
    binomMass N prob k * Real.exp (-(theta * (k : Real))))

def claim_1 : Prop :=
  ∀ (N : Nat) (prob : Real),
    1 ≤ N → 0 < prob → prob ≤ 1 →
    (∀ (z : Real) (hz : 0 < z),
      binom_abs_dev_prob N prob z ≤
        ((if prob * (1 + z) ≤ 1 then (1 : Real) else 0) +
          (if z ≤ 1 then (1 : Real) else 0)) *
          Real.exp (-((N : Real) * prob * concentration_f ⟨z, hz⟩))) ∧
    ((∀ (z : Real), 1 < z →
      binom_abs_dev_prob N prob z ≤ (N : Real) * prob) ∧
    (∀ (theta : Real), 0 < theta →
      binom_exp_neg N prob theta =
        (1 - prob + prob * Real.exp (-theta)) ^ N ∧
      (1 - prob + prob * Real.exp (-theta)) ^ N ≤
        Real.exp (-((N : Real) * prob * (1 - Real.exp (-theta))))))

end Audit.A10893s9
