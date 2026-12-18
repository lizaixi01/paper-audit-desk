import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3807s6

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

def pureAt {I : Type} [Fintype I] (C : Finset (Word I)) (d : ℕ) : Prop :=
  ∀ u ∈ traceDual C, u ≠ 0 → d ≤ weight u
def codeExists (n k d : ℕ) : Prop := ∃ C : Finset (Word (Fin n)), quantumCode C k d
set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  ∀ (n k d : ℕ) (C : Finset (Word (Fin n))), quantumCode C k d →
    (0 < k → codeExists (n+1) k d) ∧
    (2 ≤ n → pureAt C d → codeExists (n-1) (k+1) (d-1)) ∧
    ((1 < k ∨ k = 1 ∧ pureAt C d) → codeExists n (k-1) d) ∧
    (2 ≤ n → codeExists (n-1) k (d-1)) ∧
    (2 ≤ n → (∃ u ∈ C, weight u = 1) → codeExists (n-1) k d)

end Audit.A3807s6
