import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3485s8

def finGcd : (r : ℕ) → (Fin r → ℕ) → ℕ
  | 0, _ => 0
  | r + 1, f => Nat.gcd (f ⟨0, Nat.zero_lt_succ r⟩) (finGcd r (fun i => f i.succ))

def claim_1 : Prop :=
  ∀ (n : ℕ) [NeZero n] (k : ℕ) (χ : DirichletCharacter ℂ n) (w : Fin k → ℤ),
    Finset.sum (Finset.Icc (1 : ℕ) n) (fun a =>
      Finset.sum (Fintype.piFinset (fun _ : Fin k => Finset.Icc (1 : ℕ) n)) (fun b =>
        ((n.gcd (Nat.gcd (a - 1) (finGcd k b)) : ℕ) : ℂ) *
        χ (a : ZMod n) *
        Finset.prod (Finset.univ : Finset (Fin k)) (fun l =>
          Complex.exp ((2 : ℂ) * (Real.pi : ℂ) * Complex.I * (w l : ℂ) * (b l : ℂ) / (n : ℂ))))) =
    ((Nat.totient n *
      Finset.sum
        (Nat.divisors ((n / DirichletCharacter.conductor χ).gcd (finGcd k (fun l => (w l).natAbs))))
        (fun e => e ^ k) : ℕ) : ℂ)

end Audit.A3485s8
