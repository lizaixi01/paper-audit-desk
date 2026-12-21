import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A9201

noncomputable def padT (F : Type) [Field F] [Algebra (ZMod 3) F] (x : F) : ZMod 3 :=
  Algebra.trace (ZMod 3) F x

noncomputable def padD (ell m q : ℕ) (F : Type) [Field F] [Algebra (ZMod 3) F] (alpha : ZMod 3) (beta : F) : Set F :={
  x | x ≠ 0 ∧ padT F (x ^ ((q - 1) / (2 * ell ^ m)) + beta * x) = alpha
}

noncomputable def padCode (ell m q : ℕ) (F : Type) [Field F] [Algebra (ZMod 3) F] [Fintype F] (alpha : ZMod 3) (beta : F) : Set ({x : F // x ∈ padD ell m q F alpha beta} → ZMod 3) :={
  v | ∃ x : F, v = fun d => padT F (x * d.1)
}

def padDual (D : Type) [Fintype D] (C : Set (D → ZMod 3)) : Set (D → ZMod 3) :={
  v | ∀ c, c ∈ C → (∑ d : D, v d * c d) = 0
}

noncomputable def padWeight (D : Type) [Fintype D] (v : D → ZMod 3) : ℕ :=
  (Finset.univ.filter fun d => v d ≠ 0).card

noncomputable def padDualCard (D : Type) [Fintype D] (C : Set (D → ZMod 3)) : ℕ := by
  classical
  exact Fintype.card {v : D → ZMod 3 // v ∈ padDual D C}

def padJDoublePrime (ell m j : ℕ) : Prop :=
  (1 ≤ j ∧ j ≤ (ell - 1) * ell ^ (m - 1) ∧ ¬ ell ^ (m - 1) ∣ j) ∨
  ((ell - 1) * ell ^ (m - 1) < j ∧ j ≤ ell ^ m ∧ j ≠ ell ^ m) ∨
  (ell ^ m < j ∧ j ≤ 2 * ell ^ m - ell ^ (m - 1) ∧ ¬ ell ^ (m - 1) ∣ j) ∨
  (2 * ell ^ m - ell ^ (m - 1) < j ∧ j ≤ 2 * ell ^ m - 1)

def claim_1 : Prop :=
  ∀ (ell m : ℕ) (F : Type) [Field F] [Fintype F] [Algebra (ZMod 3) F],
    Nat.Prime ell → 3 < ell → 0 < m →
    orderOf (3 : ZMod (2 * ell ^ m)) = Nat.totient (2 * ell ^ m) →
    Fintype.card F = 3 ^ ((ell - 1) * ell ^ (m - 1)) →
    ∀ (alpha : ZMod 3) (beta g : F), orderOf g = Fintype.card F - 1 →
      let q := 3 ^ ((ell - 1) * ell ^ (m - 1))
      let D := {x : F // x ∈ padD ell m q F alpha beta}
      letI : Fintype D := Fintype.ofFinite D
      let C := padCode ell m q F alpha beta
      let Cdual := padDual D C
      let n := Fintype.card D
      padDualCard D C = 3 ^ (n - (ell - 1) * ell ^ (m - 1)) ∧
      ((ell % 3 = 2 ∧ m = 1 ∧ alpha = 0 ∧ beta ≠ 0 ∧
          (∃ k : ℕ, k < Fintype.card F - 1 ∧ g ^ k = beta ∧
            ¬ padJDoublePrime ell m ((2 * ell ^ m - k % (2 * ell ^ m)) % (2 * ell ^ m)))) →
        (∀ v : D → ZMod 3, v ∈ Cdual → v ≠ 0 → 3 ≤ padWeight D v)) ∧
      (¬ (ell % 3 = 2 ∧ m = 1 ∧ alpha = 0 ∧ beta ≠ 0 ∧
          (∃ k : ℕ, k < Fintype.card F - 1 ∧ g ^ k = beta ∧
            ¬ padJDoublePrime ell m ((2 * ell ^ m - k % (2 * ell ^ m)) % (2 * ell ^ m)))) →
        (∀ v : D → ZMod 3, v ∈ Cdual → v ≠ 0 → 2 ≤ padWeight D v) ∧
        (∃ v : D → ZMod 3, v ∈ Cdual ∧ v ≠ 0 ∧ padWeight D v = 2))

end Audit.A9201
