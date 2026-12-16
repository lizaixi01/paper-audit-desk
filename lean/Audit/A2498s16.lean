import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2498s16

def hamWt {m : Nat} (v : Fin m → ZMod 3) : Nat :=
  (Finset.univ.filter (fun i => v i ≠ 0)).card

def dot3 {m : Nat} (v x : Fin m → ZMod 3) : ZMod 3 :=
  ∑ i, v i * x i

def gFun (m k : Nat) (x : Fin m → ZMod 3) : ZMod 3 :=
  if x ≠ 0 ∧ hamWt x ≤ k then 1 else 0

def codeOf (m : Nat) (f : (Fin m → ZMod 3) → ZMod 3) :
    Set ({x : Fin m → ZMod 3 // x ≠ 0} → ZMod 3) :=
  {y | ∃ u : ZMod 3, ∃ v : Fin m → ZMod 3,
    ∀ x, y x = u * f x.1 + dot3 v x.1}

def codeWt {m : Nat} (c : {x : Fin m → ZMod 3 // x ≠ 0} → ZMod 3) : Nat :=
  (Finset.univ.filter (fun x => c x ≠ 0)).card

def fiveWeight {m : Nat} (C : Set ({x : Fin m → ZMod 3 // x ≠ 0} → ZMod 3)) : Prop :=
  ((fun c => codeWt c) '' {c | c ∈ C ∧ c ≠ 0}).ncard = 5

def claim_1 : Prop :=
  fiveWeight (codeOf 7 (gFun 7 2))

end Audit.A2498s16
