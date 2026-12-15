import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3807s10

def addGF4 (x y : ZMod 2 × ZMod 2) : ZMod 2 × ZMod 2 :=
  (x.1 + y.1, x.2 + y.2)

def mulGF4 (x y : ZMod 2 × ZMod 2) : ZMod 2 × ZMod 2 :=
  if x = (0, 0) then (0, 0)
  else if x = (1, 0) then y
  else if x = (0, 1) then
    if y = (0, 0) then (0, 0)
    else if y = (1, 0) then (0, 1)
    else if y = (0, 1) then (1, 1)
    else (1, 0)
  else
    if y = (0, 0) then (0, 0)
    else if y = (1, 0) then (1, 1)
    else if y = (0, 1) then (1, 0)
    else (0, 1)

def conjGF4 (x : ZMod 2 × ZMod 2) : ZMod 2 × ZMod 2 :=
  mulGF4 x x

def traceGF4 (x : ZMod 2 × ZMod 2) : ZMod 2 :=
  (addGF4 x (conjGF4 x)).1

def wtGF4 {n : Nat} (v : Fin n → ZMod 2 × ZMod 2) : Nat :=
  (Finset.univ.filter (fun i => v i ≠ (0, 0))).card

def traceInner {n : Nat} (u v : Fin n → ZMod 2 × ZMod 2) : ZMod 2 :=
  ∑ j : Fin n, traceGF4 (mulGF4 (u j) (conjGF4 (v j)))

def vecAddGF4 {n : Nat} (a b : Fin n → ZMod 2 × ZMod 2) : Fin n → ZMod 2 × ZMod 2 :=
  fun i => addGF4 (a i) (b i)

def AdditiveClosed {n : Nat} (C : Set (Fin n → ZMod 2 × ZMod 2)) : Prop :=
  (fun _ => (0, 0)) ∈ C ∧ ∀ a ∈ C, ∀ b ∈ C, vecAddGF4 a b ∈ C

def SelfOrthogonal {n : Nat} (C : Set (Fin n → ZMod 2 × ZMod 2)) : Prop :=
  ∀ u ∈ C, ∀ v ∈ C, traceInner u v = 0

def dualAddCode {n : Nat} (C : Set (Fin n → ZMod 2 × ZMod 2)) : Set (Fin n → ZMod 2 × ZMod 2) :=
  { u | ∀ v ∈ C, traceInner u v = 0 }

def simplexCode (m : Nat) : Set (Fin (2^m - 1) → ZMod 2) :=
  { v | ∃ c : Fin m → ZMod 2, ∀ i : Fin (2^m - 1),
    v i = ∑ j : Fin m, c j * (if Nat.testBit (i.val + 1) j.val then 1 else 0) }

def embedBin {n : Nat} (v : Fin n → ZMod 2) : Fin n → ZMod 2 × ZMod 2 :=
  fun i => (v i, 0)

def appendZeroGF4 (m : Nat) (v : Fin (2^m - 1) → ZMod 2 × ZMod 2) : Fin (2^m) → ZMod 2 × ZMod 2 :=
  fun i => if h : i.val < 2^m - 1 then v ⟨i.val, h⟩ else (0, 0)

def genSetP5 (m : Nat) (f : (Fin (2^m - 1) → ZMod 2) → (Fin (2^m - 1) → ZMod 2)) : Set (Fin (2^m) → ZMod 2 × ZMod 2) :=
  { v | ∃ u ∈ simplexCode m, v = appendZeroGF4 m (vecAddGF4 (embedBin u) (fun i => mulGF4 (0, 1) (embedBin (f u) i))) } ∪ { fun _ => (1, 0) } ∪ { fun _ => (0, 1) }

def claim_1 : Prop :=
  ∀ m : Nat, ∀ f : (Fin (2^m - 1) → ZMod 2) → (Fin (2^m - 1) → ZMod 2),
    (∀ u ∈ simplexCode m, f u ∈ simplexCode m) →
    (∀ u ∈ simplexCode m, ∀ v ∈ simplexCode m, f (fun i => u i + v i) = fun i => f u i + f v i) →
    (∀ u ∈ simplexCode m, ∃ v ∈ simplexCode m, f v = u) →
    (∀ u ∈ simplexCode m, f u = u → u = fun _ => 0) →
    ∃ C : Set (Fin (2^m) → ZMod 2 × ZMod 2),
      AdditiveClosed C ∧
      SelfOrthogonal C ∧
      C.ncard = 2^(m + 2) ∧
      genSetP5 m f ⊆ C ∧
      (∀ D : Set (Fin (2^m) → ZMod 2 × ZMod 2), genSetP5 m f ⊆ D → AdditiveClosed D → ∀ v ∈ C, v ∈ D) ∧
      (∀ v ∈ dualAddCode C, v ∉ C → 2 < wtGF4 v)

end Audit.A3807s10
