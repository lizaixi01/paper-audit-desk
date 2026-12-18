import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3807s10

open Finset Set
open scoped Classical BigOperators
abbrev Bit := ZMod 2
abbrev F4 := Bit × Bit
abbrev Word (I : Type) := I → F4

def traceProduct (x y : F4) : Bit := x.1*y.2+x.2*y.1
def pairing {I : Type} [Fintype I] (u v : Word I) : Bit :=
  ∑ i, traceProduct (u i) (v i)
def weight {I : Type} [Fintype I] (u : Word I) : ℕ :=
  (Finset.univ.filter (fun i => u i ≠ 0)).card

def additive {I : Type} (C : Set (Word I)) : Prop :=
  0 ∈ C ∧ ∀ u ∈ C, ∀ v ∈ C, u+v ∈ C
def traceDual {I : Type} [Fintype I] (C : Finset (Word I)) : Set (Word I) :=
  {u | ∀ v ∈ C, pairing u v = 0}
def minWeight {I : Type} [Fintype I] (C : Set (Word I)) (d : ℕ) : Prop :=
  (∃ u ∈ C, u ≠ 0 ∧ weight u = d) ∧ (∀ u ∈ C, u ≠ 0 → d ≤ weight u)

def quantumCode {I : Type} [Fintype I] (C : Finset (Word I)) (k d : ℕ) : Prop :=
  k ≤ Fintype.card I ∧ additive (C : Set (Word I)) ∧
    ((C : Set (Word I)) ⊆ traceDual C) ∧ C.card = 2^(Fintype.card I-k) ∧
    (∀ u ∈ traceDual C, u ∉ C → d ≤ weight u) ∧
    (k = 0 → traceDual C = (C : Set (Word I)) ∧ minWeight (C : Set (Word I)) d)

def rootW : F4 := (0,1)
def product (x y : F4) : F4 := (x.1*y.1+x.2*y.2, x.1*y.2+x.2*y.1+x.2*y.2)

abbrev Binary (m : ℕ) := Fin m → Bit
def simplexValue {m : ℕ} (a v : Binary m) : F4 := (∑ j, a j*v j,0)
def generatedWord {m : ℕ} (f : Binary m ≃+ Binary m) (u : Word (Binary m)) : Prop :=
  ∃ a : Binary m, ∃ s t : Bit, ∀ v,
    u v = simplexValue a v + product rootW (simplexValue (f a) v) + (s,t)
noncomputable def codeG {m : ℕ} (f : Binary m ≃+ Binary m) : Finset (Word (Binary m)) :=
  Finset.univ.filter (generatedWord f)

set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  ∀ (m : ℕ) (f : Binary m ≃+ Binary m), 0 < m →
    (∀ a : Binary m, f a = a → a = 0) →
    (codeG f).card = 2^(m+2) ∧ quantumCode (codeG f) (2^m-m-2) 3

end Audit.A3807s10
