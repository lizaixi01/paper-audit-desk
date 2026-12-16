import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2532s6

noncomputable def signedStirlingFirstKind : Nat → Nat → Int
  | 0, k => if k = 0 then 1 else 0
  | n + 1, 0 => 0
  | n + 1, k + 1 => signedStirlingFirstKind n k - (n : Int) * signedStirlingFirstKind n (k + 1)

noncomputable def modifiedPolyexponential (k : Int) (z : ℂ) : ℂ :=
  ∑' m : Nat, z ^ (m + 1) / ((m.factorial : ℂ) * ((m + 1 : ℕ) : ℂ) ^ k)

noncomputable def degenerateDaeheeGeneratingFunction (lam : ℝ) (k : Int) (t : ℂ) : ℂ :=
  if t = 0 then 1
  else modifiedPolyexponential k ((lam : ℂ) * Complex.log (1 + t)) / ((lam : ℂ) * t)

noncomputable def multipleDegenerateDaeheeNumber (lam : ℝ) (k : Int) (n : ℕ) : ℂ :=
  iteratedDeriv n (degenerateDaeheeGeneratingFunction lam k) 0 / (n.factorial : ℂ)

def claim_1 : Prop :=
  ∀ (n : ℕ) (lam : ℝ) (k : Int),
    multipleDegenerateDaeheeNumber lam k n =
      (1 / ((n + 1 : ℕ) : ℂ)) *
        ∑ m ∈ Finset.Icc 1 (n + 1),
          ((lam : ℂ) ^ (m - 1) / ((m : ℂ) ^ (k - 1))) *
            (signedStirlingFirstKind (n + 1) m : ℂ)

end Audit.A2532s6
