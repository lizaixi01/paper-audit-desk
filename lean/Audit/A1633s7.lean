import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A1633s7

noncomputable def quadraticCharacter {F : Type} [Field F] (x : F) : Int := by
  classical
  exact if x = 0 then 0 else if ∃ y : F, y * y = x then 1 else -1

def U_1 (F : Type) [Field F] : Set F :=
  {u : F | quadraticCharacter (u + 1) = quadraticCharacter (u - 1)}

def U_10 (F : Type) [Field F] : Set F :=
  {u : F | quadraticCharacter (u + 1) = quadraticCharacter (u - 1) ∧ quadraticCharacter (u - 1) = -quadraticCharacter (5 * u + 3)}

def U_11 (F : Type) [Field F] : Set F :=
  {u : F | quadraticCharacter (u + 1) = quadraticCharacter (u - 1) ∧ quadraticCharacter (u - 1) = -quadraticCharacter (5 * u - 3)}

def U_12 (F : Type) [Field F] : Set F :=
  {u : F | quadraticCharacter (u + 1) = quadraticCharacter (u - 1) ∧ quadraticCharacter (u - 1) = quadraticCharacter (5 * u + 3) ∧ quadraticCharacter (5 * u + 3) = quadraticCharacter (5 * u - 3)}

def claim_1 : Prop :=
  ∀ (p n : Nat) (F : Type) [Field F] [Fintype F],
    p.Prime → Odd p → 0 < n → p ^ n % 4 = 3 → Fintype.card F = p ^ n →
    ((Nat.card ↥(U_1 F) : ℚ) = ((p ^ n : ℚ) - 3) / 2 ∧
    (Nat.card ↥(U_10 F ∪ U_11 F) : ℚ) = ((p ^ n : ℚ) - 1 + 2 * ((quadraticCharacter (5 : F) : ℚ))) / 4 ∧
    (19 < p ^ n → 0 < Nat.card ↥(U_12 F)))

end Audit.A1633s7
