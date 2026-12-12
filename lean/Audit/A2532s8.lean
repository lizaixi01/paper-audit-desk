import Mathlib

set_option autoImplicit false

namespace Audit.A2532s8

noncomputable def fallingReal (x : ℝ) : ℕ → ℝ
  | 0 => 1
  | n + 1 => fallingReal x n * (x - (n : ℝ))

noncomputable def logLamCoeff (lam : ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => fallingReal (lam - 1) n / (Nat.factorial (n + 1) : ℝ)

noncomputable def powCoeff (lam : ℝ) : ℕ → ℕ → ℝ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | r + 1, N => ∑ i ∈ Finset.range (N + 1), logLamCoeff lam i * powCoeff lam r (N - i)

noncomputable def stirlingDegFirst (lam : ℝ) (n k : ℕ) : ℝ :=
  (Nat.factorial n : ℝ) / (Nat.factorial k : ℝ) * powCoeff lam k n

noncomputable def daeheeDegOrder (n : ℕ) (lam : ℝ) (r : ℕ) : ℝ :=
  (Nat.factorial n : ℝ) * powCoeff lam r (n + r)

def claim_1 : Prop :=
  ∀ (n : ℕ) (lam : ℝ) (r : ℕ),
    daeheeDegOrder n lam r =
      1 / (Nat.choose (n + r) n : ℝ) * stirlingDegFirst lam (n + r) r

end Audit.A2532s8
