import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3077s4

def admissibleTuples (k n : ℕ) : Finset (Fin k → ℕ) :=
  (Fintype.piFinset (fun _ : Fin k => Finset.Icc 1 n)).filter
    (fun a => Nat.Coprime (∏ i, a i) n ∧ Nat.Coprime (∑ i, a i) n)

def varphiK (k n : ℕ) : ℕ := (admissibleTuples k n).card

def moebiusConv (f : ℕ → ℂ) (d : ℕ) : ℂ :=
  ∑ e ∈ d.divisors, (ArithmeticFunction.moebius e : ℂ) * f (d / e)

def claim_1 : Prop :=
  ∀ (f : ℕ → ℂ) (k n : ℕ),
    (∑ a ∈ admissibleTuples k n, f (Nat.gcd ((∑ i, a i) - 1) n))
      = (varphiK k n : ℂ) * ∑ d ∈ n.divisors, moebiusConv f d / (Nat.totient d : ℂ)

end Audit.A3077s4
