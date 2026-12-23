import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2498s21

def wtVec {ι : Type*} [Fintype ι] (x : ι → ZMod 3) : ℕ :=
  (Finset.univ.filter (fun i => x i ≠ 0)).card

def g52 (x : Fin 5 → ZMod 3) : ZMod 3 :=
  if x ≠ 0 ∧ wtVec x ≤ 2 then 1 else 0

def dot5 (v x : Fin 5 → ZMod 3) : ZMod 3 :=
  ∑ i : Fin 5, v i * x i

abbrev NonzeroVec5 : Type :=
  {x : Fin 5 → ZMod 3 // x ≠ 0}

def codeword52 (p : ZMod 3 × (Fin 5 → ZMod 3)) :
    NonzeroVec5 → ZMod 3 :=
  fun x => p.1 * g52 x.1 + dot5 p.2 x.1

def code52 : Submodule (ZMod 3) (NonzeroVec5 → ZMod 3) :=
  Submodule.span (ZMod 3) (Set.range codeword52)

noncomputable def codeWeightCount52 (w : ℕ) : ℕ :=
  Nat.card {c : code52 // wtVec (c : NonzeroVec5 → ZMod 3) = w}

def Covers52 (u v : NonzeroVec5 → ZMod 3) : Prop :=
  ∀ i : NonzeroVec5, v i ≠ 0 → u i ≠ 0

def code52IsMinimal : Prop :=
  ∀ c : code52, ∀ d : code52,
    Covers52 (c : NonzeroVec5 → ZMod 3) (d : NonzeroVec5 → ZMod 3) →
      ∃ a : ZMod 3, (d : NonzeroVec5 → ZMod 3) = a • (c : NonzeroVec5 → ZMod 3)

noncomputable def claim_1 : Prop :=
  Nat.card NonzeroVec5 = 242 ∧
  Module.finrank (ZMod 3) code52 = 6 ∧
  (∀ c : code52, c ≠ 0 → 50 ≤ wtVec (c : NonzeroVec5 → ZMod 3)) ∧
  (∃ c : code52, c ≠ 0 ∧ wtVec (c : NonzeroVec5 → ZMod 3) = 50) ∧
  (∀ c : code52, c ≠ 0 → wtVec (c : NonzeroVec5 → ZMod 3) ≤ 185) ∧
  (∃ c : code52, c ≠ 0 ∧ wtVec (c : NonzeroVec5 → ZMod 3) = 185) ∧
  code52IsMinimal ∧
  (∀ w : ℕ, codeWeightCount52 w =
    if w = 0 then 1
    else if w = 50 then 2
    else if w = 158 then 320
    else if w = 162 then 242
    else if w = 167 then 144
    else if w = 185 then 20
    else 0) ∧
  (50 : ℚ) / 185 < (2 : ℚ) / 3

end Audit.A2498s21
