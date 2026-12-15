import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3537s22

open Polynomial

noncomputable def den20 (F : Type*) [Field F] (l : F) : Ideal F[X] :=
  Ideal.span {X ^ (20 : ℕ) - C l}

noncomputable def codeOf (F : Type*) [Field F] (l : F) (g : F[X]) :
    Ideal (F[X] ⧸ den20 F l) :=
  (Ideal.span {g}).map (Ideal.Quotient.mk (den20 F l))

noncomputable def IsConstacyclicCode20 (F : Type*) [Field F] (l : F)
    (C : Ideal (F[X] ⧸ den20 F l)) : Prop :=
  ∀ c ∈ C, Ideal.Quotient.mk (den20 F l) (X : F[X]) * c ∈ C

noncomputable def t5 (F : Type*) [Field F] (ξ : F) (iA i iG k : ℕ) : Prop :=
  (ξ ^ iA) ^ (20 : ℕ) * ξ ^ i = ξ ^ (3 * k) ∧
    ∀ j : ℕ, j ≤ 5 →
      IsConstacyclicCode20 F (ξ ^ i)
        (codeOf F (ξ ^ i) ((X ^ 4 - C (ξ ^ iG)) ^ j)) ∧
        Nat.card (codeOf F (ξ ^ i) ((X ^ 4 - C (ξ ^ iG)) ^ j)) = 25 ^ (20 - 4 * j)

noncomputable def t6 (F : Type*) [Field F] (ξ : F) (iA i iG k : ℕ) : Prop :=
  (ξ ^ iA) ^ (20 : ℕ) * ξ ^ i = ξ ^ (6 * k) ∧
    ∀ j0 j1 : ℕ, j0 ≤ 5 → j1 ≤ 5 →
      IsConstacyclicCode20 F (ξ ^ i)
        (codeOf F (ξ ^ i)
          ((X ^ 2 - C (ξ ^ iG)) ^ j0 * (X ^ 2 + C (ξ ^ iG)) ^ j1)) ∧
        Nat.card (codeOf F (ξ ^ i)
          ((X ^ 2 - C (ξ ^ iG)) ^ j0 * (X ^ 2 + C (ξ ^ iG)) ^ j1))
          = 25 ^ (20 - 2 * j0 - 2 * j1)

def claim_1 : Prop :=
  ∀ (F : Type*) [Field F] [Fintype F], Fintype.card F = 25 →
    ∀ ξ : F, IsPrimitiveRoot ξ 24 →
      t5 F ξ 4 1 5 3 ∧
      t5 F ξ 23 5 5 3 ∧
      t5 F ξ 6 9 21 3 ∧
      t5 F ξ 1 13 14 3 ∧
      t5 F ξ 2 17 13 3 ∧
      t5 F ξ 3 21 9 3 ∧
      t5 F ξ 0 3 15 1 ∧
      t5 F ξ 1 7 11 1 ∧
      t5 F ξ 2 11 7 1 ∧
      t5 F ξ 3 15 3 1 ∧
      t5 F ξ 4 19 23 1 ∧
      t5 F ξ 5 23 19 1 ∧
      t6 F ξ 23 2 5 1 ∧
      t6 F ξ 6 6 15 1 ∧
      t6 F ξ 1 10 1 1 ∧
      t6 F ξ 2 14 23 1 ∧
      t6 F ξ 3 18 18 1 ∧
      t6 F ξ 4 22 11 1

end Audit.A3537s22
