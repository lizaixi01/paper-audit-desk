import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3485s7

def finGcd : (r : ℕ) → (Fin r → ℕ) → ℕ
  | 0, _ => 0
  | r + 1, f => Nat.gcd (f ⟨0, Nat.zero_lt_succ r⟩) (finGcd r (fun i => f i.succ))

def claim_1 : Prop :=
  ∀ (n : ℕ) [NeZero n] (m k : ℕ) (F : ℕ → ℂ) (s : Fin m → ℤ) (w : Fin k → ℤ)
    (χ : Fin m → DirichletCharacter ℂ n),
    (∃ j : Fin m, 1 < Int.gcd (s j) (DirichletCharacter.conductor (χ j) : ℤ)) →
    Finset.sum (Fintype.piFinset (fun _ : Fin m => Finset.Icc (1 : ℕ) n)) (fun a =>
      Finset.sum (Fintype.piFinset (fun _ : Fin k => Finset.Icc (1 : ℕ) n)) (fun b =>
        F (n.gcd (Nat.gcd
          (finGcd m (fun j => ((a j : ℤ) - s j).natAbs))
          (finGcd k b))) *
        Finset.prod (Finset.univ : Finset (Fin m)) (fun j => χ j (a j : ZMod n)) *
        Finset.prod (Finset.univ : Finset (Fin k)) (fun l =>
          Complex.exp ((2 : ℂ) * (Real.pi : ℂ) * Complex.I * (w l : ℂ) * (b l : ℂ) / (n : ℂ))))) = 0

end Audit.A3485s7
