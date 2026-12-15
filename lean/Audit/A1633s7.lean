import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A1633s7

noncomputable def quadraticCharacter (K : Type) [Field K] [Fintype K]
    [DecidableEq K] (x : K) : ℤ :=
  if x = 0 then
    0
  else if x ^ ((Nat.card K - 1) / 2) = 1 then
    1
  else
    -1

noncomputable def u0 (K : Type) [Field K] [Fintype K] [DecidableEq K] : Finset K :=
  Finset.univ.filter fun u =>
    quadraticCharacter K (u + 1) ≠ quadraticCharacter K (u - 1)

noncomputable def u1 (K : Type) [Field K] [Fintype K] [DecidableEq K] : Finset K :=
  Finset.univ.filter fun u =>
    quadraticCharacter K (u + 1) = quadraticCharacter K (u - 1)

noncomputable def u10 (K : Type) [Field K] [Fintype K] [DecidableEq K] : Finset K :=
  Finset.univ.filter fun u =>
    quadraticCharacter K (u + 1) = quadraticCharacter K (u - 1) ∧
      quadraticCharacter K (u - 1) = -quadraticCharacter K (5 * u + 3)

noncomputable def u11 (K : Type) [Field K] [Fintype K] [DecidableEq K] : Finset K :=
  Finset.univ.filter fun u =>
    quadraticCharacter K (u + 1) = quadraticCharacter K (u - 1) ∧
      quadraticCharacter K (u - 1) = -quadraticCharacter K (5 * u - 3)

noncomputable def u12 (K : Type) [Field K] [Fintype K] [DecidableEq K] : Finset K :=
  Finset.univ.filter fun u =>
    quadraticCharacter K (u + 1) = quadraticCharacter K (u - 1) ∧
      quadraticCharacter K (u - 1) = quadraticCharacter K (5 * u + 3) ∧
      quadraticCharacter K (5 * u + 3) = quadraticCharacter K (5 * u - 3)

def claim_1 : Prop :=
  ∀ (p n : ℕ) (K : Type) [Field K] [Fintype K] [DecidableEq K],
    Nat.Prime p →
    p % 2 = 1 →
    0 < n →
    Nat.card K = p ^ n →
    p ^ n % 4 = 3 →
    (2 * ((u1 K).card : ℤ) = (p ^ n : ℤ) - 3) ∧
    (4 * ((u10 K ∪ u11 K).card : ℤ) =
      (p ^ n : ℤ) - 1 + 2 * quadraticCharacter K 5) ∧
    (p ^ n > 19 → 0 < (u12 K).card)

end Audit.A1633s7
