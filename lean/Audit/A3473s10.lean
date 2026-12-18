import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3473s10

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

def optimal {n : ℕ} (C : Submodule (ZMod 3) (Fin n → ZMod 3)) (d : ℕ) : Prop :=
  distance C d ∧
  ∀ (D : Submodule (ZMod 3) (Fin n → ZMod 3)) (d' : ℕ),
    Module.finrank (ZMod 3) D = Module.finrank (ZMod 3) C →
    distance D d' → d' ≤ d

noncomputable def enumerator {n : ℕ} (C : Submodule (ZMod 3) (Fin n → ZMod 3)) : Polynomial ℕ :=
  letI : Fintype C := Fintype.ofFinite C
  ∑ c : C, (Polynomial.X : Polynomial ℕ)^(hammingNorm c.1)

set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] [Algebra (ZMod 3) F],
    Fintype.card F = 27 →
    ∀ pi : F, IsPrimitiveRoot pi 26 →
      let C := code 3 2 pi
      cyclic C ∧ Module.finrank (ZMod 3) C = 6 ∧ distance C 15 ∧ optimal C 15 ∧
      enumerator C = 1 + Polynomial.C (312^15) +
        Polynomial.C 260 * Polynomial.X^18 + Polynomial.C 156 * Polynomial.X^21

end Audit.A3473s10
