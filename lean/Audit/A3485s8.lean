import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3485s8

noncomputable def lam (n : ℕ) (w : ℤ) (b : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (w : ℂ) * (b : ℂ) / (n : ℂ))

def sigma (k : ℕ) (t : ℕ) : ℕ := ∑ d ∈ Nat.divisors t, d ^ k

def claim_1 : Prop :=
  ∀ (n k : ℕ) (χ : DirichletCharacter ℂ n) (w : Fin k → ℤ),
    let d := χ.conductor
    ∑ a ∈ Finset.Icc 1 n,
      ∑ b ∈ Fintype.piFinset (fun _ : Fin k => Finset.Icc 1 n),
        ((Nat.gcd (a - 1)
          (Finset.gcd Finset.univ (fun i : Fin k => Nat.gcd (b i) n)) : ℂ) *
          χ a * ∏ ℓ : Fin k, lam n (w ℓ) (b ℓ)) =
      (Nat.totient n : ℂ) *
        (sigma k (Finset.gcd Finset.univ
          (fun i : Option (Fin k) =>
            match i with
            | none => n / d
            | some ℓ => (w ℓ).natAbs)) : ℂ)

end Audit.A3485s8
