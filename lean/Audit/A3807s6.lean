import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3807s6

structure GF4 where
  a : ZMod 2
  b : ZMod 2
  deriving DecidableEq

def GF4.zero : GF4 := ⟨0, 0⟩

def GF4.add (x y : GF4) : GF4 :=
  ⟨x.a + y.a, x.b + y.b⟩

def GF4.mul (x y : GF4) : GF4 :=
  ⟨x.a * y.a + x.b * y.b,
    x.a * y.b + x.b * y.a + x.b * y.b⟩

def GF4.conjugate (x : GF4) : GF4 :=
  ⟨x.a + x.b, x.b⟩

def GF4.trace (x : GF4) : ZMod 2 := x.b

def zeroVector (n : ℕ) : Fin n → GF4 :=
  fun _ => GF4.zero

def traceInnerProduct (n : ℕ) (u v : Fin n → GF4) : Prop :=
  ∀ i, GF4.trace (GF4.mul (u i) (GF4.conjugate (v i))) = 0

def hammingWeight (n : ℕ) (u : Fin n → GF4) : ℕ :=
  Finset.univ.sum fun i => if u i ≠ GF4.zero then 1 else 0

structure AdditiveCode (n : ℕ) where
  carrier : Set (Fin n → GF4)
  zero_mem : zeroVector n ∈ carrier
  add_closed : ∀ u v, u ∈ carrier → v ∈ carrier →
    (fun i => GF4.add (u i) (v i)) ∈ carrier

def traceDual (n : ℕ) (C : AdditiveCode n) : Set (Fin n → GF4) :=
  {u | ∀ v ∈ C.carrier, traceInnerProduct n u v}

def QuantumCode (n k d : ℕ) (C : AdditiveCode n) : Prop :=
  C.carrier ⊆ traceDual n C ∧
  Nat.card C.carrier = 2 ^ (n - k) ∧
  ∀ u ∈ traceDual n C, u ∉ C.carrier → d ≤ hammingWeight n u

def PureCode (n k d : ℕ) (C : AdditiveCode n) : Prop :=
  ∀ u ∈ traceDual n C, u ≠ zeroVector n → d ≤ hammingWeight n u

def QuantumCodeExists (n k d : ℕ) : Prop :=
  ∃ C : AdditiveCode n, QuantumCode n k d C

def ContainsWeightOne (n : ℕ) (C : AdditiveCode n) : Prop :=
  ∃ u ∈ C.carrier, hammingWeight n u = 1

def claim_1 : Prop :=
  ∀ (n k d : ℕ) (C : AdditiveCode n),
    QuantumCode n k d C →
      (k > 0 →
        QuantumCodeExists (n + 1) k d) ∧
      (PureCode n k d C ∧ n ≥ 2 →
        QuantumCodeExists (n - 1) (k + 1) (d - 1)) ∧
      (k > 1 ∨ (k = 1 ∧ PureCode n k d C) →
        QuantumCodeExists n (k - 1) d) ∧
      (n ≥ 2 →
        QuantumCodeExists (n - 1) k (d - 1)) ∧
      (n ≥ 2 ∧ ContainsWeightOne n C →
        QuantumCodeExists (n - 1) k d)

end Audit.A3807s6
