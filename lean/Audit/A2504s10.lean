import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2504s10

abbrev V : Type := Fin 8 → ZMod 4

def vec8 (a0 a1 a2 a3 a4 a5 a6 a7 : ZMod 4) : V :=
  fun i =>
    match i.val with
    | 0 => a0
    | 1 => a1
    | 2 => a2
    | 3 => a3
    | 4 => a4
    | 5 => a5
    | 6 => a6
    | _ => a7

def s3 : Set V :=
  {vec8 1 1 3 2 3 0 0 0,
   vec8 1 0 1 3 2 3 0 0,
   vec8 1 0 0 1 3 2 3 0,
   vec8 1 0 0 0 1 3 2 3}

def codewords : Set V :=
  ↑(Submodule.span (ZMod 4) s3)

noncomputable def lpoly : Polynomial (ZMod 4) := 1

noncomputable def f2poly : Polynomial (ZMod 4) :=
  Polynomial.X ^ 3 + 2 * Polynomial.X ^ 2 + Polynomial.X + 3

noncomputable def g2poly : Polynomial (ZMod 4) :=
  Polynomial.X ^ 3 + 2 * Polynomial.X ^ 2 + Polynomial.X + 3

noncomputable def secondGenerator : Polynomial (ZMod 4) :=
  3 * Polynomial.X ^ 3 + 2 * Polynomial.X ^ 2 + 3 * Polynomial.X + 1

def doubleShift (c : V) : V :=
  fun i =>
    if i.val = 0 then
      c ⟨0, by omega⟩
    else
      c ⟨(i.val + 5) % 7 + 1, by omega⟩

def leeWeight (a : ZMod 4) : Nat :=
  if a = 0 then 0
  else if a = 1 then 1
  else if a = 2 then 2
  else 1

def vectorLeeWeight (c : V) : Nat :=
  ∑ i : Fin 8, leeWeight (c i)

def leeDistance (c d : V) : Nat :=
  vectorLeeWeight (fun i => c i - d i)

def graySymbol (a : ZMod 4) : Fin 2 × Fin 2 :=
  if a = 0 then (0, 0)
  else if a = 1 then (0, 1)
  else if a = 2 then (1, 1)
  else (1, 0)

def grayMap (c : V) : Fin 16 → Fin 2 :=
  fun j =>
    let p := graySymbol (c ⟨j.val / 2, by omega⟩)
    if j.val % 2 = 0 then p.1 else p.2

noncomputable def codewordCount : Nat := by
  classical
  exact (Finset.univ.filter fun c : V => c ∈ codewords).card

noncomputable def grayImageCount : Nat := by
  classical
  exact (Finset.univ.filter fun g : Fin 16 → Fin 2 =>
    ∃ c ∈ codewords, g = grayMap c).card

noncomputable def xVar : Polynomial (Polynomial Nat) :=
  Polynomial.C Polynomial.X

noncomputable def yVar : Polynomial (Polynomial Nat) :=
  Polynomial.X

noncomputable def term (n a b : Nat) : Polynomial (Polynomial Nat) :=
  Polynomial.C (Polynomial.C n) * xVar ^ a * yVar ^ b

noncomputable def leeWeightEnumerator : Polynomial (Polynomial Nat) := by
  classical
  exact ∑ c ∈ Finset.univ.filter (fun c : V => c ∈ codewords),
    term 1 (16 - vectorLeeWeight c) (vectorLeeWeight c)

noncomputable def printedEnumerator : Polynomial (Polynomial Nat) :=
  term 1 16 0 +
  term 112 2 6 +
  term 30 8 8 +
  term 112 2 10 +
  term 1 0 16

def claim_1 : Prop :=
  lpoly = 1 ∧
  f2poly = Polynomial.X ^ 3 + 2 * Polynomial.X ^ 2 + Polynomial.X + 3 ∧
  g2poly = Polynomial.X ^ 3 + 2 * Polynomial.X ^ 2 + Polynomial.X + 3 ∧
  f2poly + 2 * g2poly = secondGenerator ∧
  (∀ c ∈ codewords, doubleShift c ∈ codewords) ∧
  codewords =
    ↑(Submodule.span (ZMod 4)
      {vec8 1 1 3 2 3 0 0 0,
       vec8 1 0 1 3 2 3 0 0,
       vec8 1 0 0 1 3 2 3 0,
       vec8 1 0 0 0 1 3 2 3}) ∧
  codewordCount = 4 ^ 4 ∧
  (∀ c ∈ codewords, ∀ d ∈ codewords, c ≠ d → 6 ≤ leeDistance c d) ∧
  (∃ c ∈ codewords, ∃ d ∈ codewords, c ≠ d ∧ leeDistance c d = 6) ∧
  grayImageCount = 2 ^ 8 ∧
  leeWeightEnumerator = printedEnumerator

end Audit.A2504s10
