import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3473s17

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

def dual {n : ℕ} (C : Submodule (ZMod 3) (Fin n → ZMod 3)) :
    Submodule (ZMod 3) (Fin n → ZMod 3) :=
  Submodule.span (ZMod 3) {d | ∀ c ∈ C, ∑ i : Fin n, c i * d i = 0}

set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  ∀ (m k : ℕ), 0 < m → 0 < k →
    let e := Nat.gcd m k
    let s := m/e
    Odd s → 3 ≤ s → Even k → Odd e →
    ∀ (F : Type) [Field F] [Fintype F] [Algebra (ZMod 3) F],
      Fintype.card F = 3^m →
      ∀ pi : F, IsPrimitiveRoot pi (3^m-1) →
        let D := dual (code m k pi)
        cyclic D ∧ Module.finrank (ZMod 3) D = 3^m-1-2*m ∧ optimal D 4

end Audit.A3473s17
