import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3489s22

noncomputable def oddSpins (N : ℕ) := Fin N → Bool

def reverseSpin {N : ℕ} (s : oddSpins N) : oddSpins N :=
  fun i => s i.rev

def complementSpin {N : ℕ} (s : oddSpins N) : oddSpins N :=
  fun i => !(s i)

def alternateSpin {N : ℕ} (s : oddSpins N) : oddSpins N :=
  fun i => if i.val % 2 = 0 then !(s i) else s i

def identitySpin {N : ℕ} (s : oddSpins N) : oddSpins N := s

def RA {N : ℕ} (s : oddSpins N) : oddSpins N :=
  alternateSpin (reverseSpin s)

def RCA {N : ℕ} (s : oddSpins N) : oddSpins N :=
  alternateSpin (complementSpin (reverseSpin s))

def oddOrbit {N : ℕ} (s : oddSpins N) : Set (oddSpins N) :=
  {t | t = s ∨ t = reverseSpin s ∨ t = complementSpin s ∨
    t = alternateSpin s ∨ t = RA s ∨ t = RCA s ∨
    t = reverseSpin (complementSpin s) ∨
    t = complementSpin (alternateSpin s)}

def oddOrbitSetoid (N : ℕ) : Setoid (oddSpins N) where
  r s t := oddOrbit s = oddOrbit t
  iseqv := {
    refl := fun _ => rfl
    symm := fun h => h.symm
    trans := fun h₁ h₂ => h₁.trans h₂
  }

noncomputable def cOdd (N : ℕ) : ℕ :=
  Nat.card (Quotient (oddOrbitSetoid N))

def fixedOdd {N : ℕ} (g : oddSpins N → oddSpins N) : Set (oddSpins N) :=
  {s | g s = s}

def claim_1 : Prop :=
  ∀ n : ℕ,
    (Odd n →
      cOdd (2 * n + 1) =
        ((Nat.card (fixedOdd (identitySpin (N := 2 * n + 1))) +
          Nat.card (fixedOdd (reverseSpin (N := 2 * n + 1))) +
          Nat.card (fixedOdd (RA (N := 2 * n + 1)))) : ℚ) / 8 ∧
      (cOdd (2 * n + 1) : ℚ) =
        (2 : ℚ) ^ ((2 * n + 1 : ℕ) - 3 : ℤ) +
        (2 : ℚ) ^ (((2 * n + 1 : ℕ) - 1 : ℤ) / 2 - 1 : ℤ)) ∧
    (Even n →
      cOdd (2 * n + 1) =
        ((Nat.card (fixedOdd (identitySpin (N := 2 * n + 1))) +
          Nat.card (fixedOdd (reverseSpin (N := 2 * n + 1))) +
          Nat.card (fixedOdd (RCA (N := 2 * n + 1)))) : ℚ) / 8 ∧
      (cOdd (2 * n + 1) : ℚ) =
        (2 : ℚ) ^ ((2 * n + 1 : ℕ) - 3 : ℤ) +
        (2 : ℚ) ^ (((2 * n + 1 : ℕ) - 1 : ℤ) / 2 - 1 : ℤ))

end Audit.A3489s22
