import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3473s14

open scoped BigOperators

noncomputable def word (m k : ℕ) {F : Type} [Field F] [Fintype F] [Algebra (ZMod 3) F]
    (pi : F) (a b : F) : Fin (3^m-1) → ZMod 3 :=
  fun t => Algebra.trace (ZMod 3) F (a*(-pi)^t.val + b*pi^(((3^k+1)/2)*t.val))

noncomputable def code (m k : ℕ) {F : Type} [Field F] [Fintype F] [Algebra (ZMod 3) F]
    (pi : F) : Submodule (ZMod 3) (Fin (3^m-1) → ZMod 3) :=
  Submodule.span (ZMod 3) (Set.range (fun ab : F × F => word m k pi ab.1 ab.2))

def rotate {n : ℕ} (c : Fin n → ZMod 3) : Fin n → ZMod 3 :=
  fun i => c ⟨(i.val + n - 1) % n,
    Nat.mod_lt _ (Nat.pos_of_ne_zero (fun h => Fin.elim0 (h ▸ i)))⟩

def cyclic {n : ℕ} (C : Submodule (ZMod 3) (Fin n → ZMod 3)) : Prop :=
  ∀ c ∈ C, rotate c ∈ C

def distance {n : ℕ} (C : Submodule (ZMod 3) (Fin n → ZMod 3)) (d : ℕ) : Prop :=
  (∀ c ∈ C, c ≠ 0 → d ≤ hammingNorm c) ∧
  ∃ c ∈ C, c ≠ 0 ∧ hammingNorm c = d

noncomputable def enumerator {n : ℕ} (C : Submodule (ZMod 3) (Fin n → ZMod 3)) : Polynomial ℕ :=
  letI : Fintype C := Fintype.ofFinite C
  ∑ c : C, (Polynomial.X : Polynomial ℕ)^(hammingNorm c.1)

set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] [Algebra (ZMod 3) F],
    Fintype.card F = 729 →
    ∀ pi : F, IsPrimitiveRoot pi 728 →
      let C := code 6 2 pi
      cyclic C ∧ Module.finrank (ZMod 3) C = 12 ∧ distance C 432 ∧
      enumerator C = 1 + Polynomial.C (32760^432) +
        Polynomial.C 472472 * Polynomial.X^486 + Polynomial.C 26208 * Polynomial.X^540

end Audit.A3473s14
