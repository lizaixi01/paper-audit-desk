import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4037s7

open Finset
open scoped Classical

abbrev Four := ZMod 2 × ZMod 2
abbrev Word (n : ℕ) := Fin n → Four
abbrev BinaryWord (n : ℕ) := Fin n → ZMod 2

-- Coordinates of a field element in the basis 1,ω, with ω²=1+ω.
def timesOmega {n : ℕ} (w : Word n) : Word n :=
  fun i => ((w i).2, (w i).1+(w i).2)

def traceInner {n : ℕ} (u w : Word n) : ZMod 2 :=
  ∑ i : Fin n, ((u i).1*(w i).2 + (u i).2*(w i).1)

def dualCode {n : ℕ} (C : Set (Word n)) : Set (Word n) :=
  {u | ∀ w ∈ C, traceInner u w = 0}

def weight {n : ℕ} (w : Word n) : ℕ :=
  (univ.filter (fun i : Fin n => w i ≠ 0)).card

def linear {n : ℕ} (C : Finset (Word n)) : Prop :=
  (0 ∈ C ∧ ∀ u ∈ C, ∀ w ∈ C, u+w ∈ C) ∧
  ∀ u ∈ C, timesOmega u ∈ C

def minimumNonzero {n : ℕ} (C : Set (Word n)) (d : ℕ) : Prop :=
  (∀ u ∈ C, u ≠ 0 → d ≤ weight u) ∧
  ∃ u ∈ C, u ≠ 0 ∧ weight u = d

def quantumLinear {n : ℕ} (k d : ℕ) (C : Finset (Word n)) : Prop :=
  k ≤ n ∧ C.card = 2^(n-k) ∧ linear C ∧
  (∀ u ∈ C, u ∈ dualCode (C : Set (Word n))) ∧
  (∀ u ∈ dualCode (C : Set (Word n)), u ∉ C → d ≤ weight u) ∧
  (k = 0 → dualCode (C : Set (Word n)) = (C : Set (Word n)) ∧
    minimumNonzero (C : Set (Word n)) d)

def binaryWeight {n : ℕ} (a : BinaryWord n) : ℕ :=
  (univ.filter (fun i : Fin n => a i ≠ 0)).card

def annihilatesSupports {n : ℕ} (a : BinaryWord n) (C : Finset (Word n)) : Prop :=
  ∀ u ∈ C, (∑ i : Fin n, a i * (if u i = 0 then 0 else 1)) = 0

set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  ∀ n k d : ℕ, ∀ C : Finset (Word n), quantumLinear k d C →
    ∀ (a : BinaryWord n) (m : ℕ), binaryWeight a = m → annihilatesSupports a C →
      ∃ k' d' : ℕ, k-m ≤ k' ∧ d ≤ d' ∧
        ∃ D : Finset (Word (n-m)), quantumLinear k' d' D

end Audit.A4037s7
