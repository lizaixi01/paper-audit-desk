import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3807s7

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

def linearCode {I : Type} (C : Finset (Word I)) : Prop :=
  additive (C : Set (Word I)) ∧
    ∀ u ∈ C, (fun i => product rootW (u i)) ∈ C
def linearExists (n k d : ℕ) : Prop :=
  ∃ C : Finset (Word (Fin n)), quantumCode C k d ∧ linearCode C

abbrev Binary (n : ℕ) := Fin n → Bit
def binaryWeight {n : ℕ} (a : Binary n) : ℕ :=
  (Finset.univ.filter (fun i : Fin n => a i ≠ 0)).card
def supportOrthogonal {n : ℕ} (C : Finset (Word (Fin n))) (b : Binary n) : Prop :=
  ∀ u ∈ C, ∑ i : Fin n, b i*(if u i = 0 then 0 else 1) = 0

set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  ∀ (n k d : ℕ) (C : Finset (Word (Fin n))), quantumCode C k d → linearCode C →
    ∀ a : Binary n, supportOrthogonal C a →
      ∃ k' d', k-binaryWeight a ≤ k' ∧ d ≤ d' ∧ linearExists (n-binaryWeight a) k' d'

end Audit.A3807s7
