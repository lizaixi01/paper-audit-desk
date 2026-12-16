import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A1998s3

def vec2 (a b : ZMod 3) : Fin 2 → ZMod 3 :=
  fun j => if j.val = 0 then a else b

def eVec (k : ℕ) (i : ℕ) : Fin k → ZMod 3 :=
  fun j => if j.val = i then 1 else 0

def snocVec {k : ℕ} (v : Fin k → ZMod 3) (a : ZMod 3) : Fin (k + 1) → ZMod 3 :=
  fun i => if h : i.val < k then v ⟨i.val, h⟩ else a

def hatCode {k : ℕ} (C : List (Fin k → ZMod 3)) : List (Fin k → ZMod 3) :=
  (C.take (C.length - 1)).tail

def stepA {k : ℕ} (C : List (Fin k → ZMod 3)) : List (Fin (k + 1) → ZMod 3) :=
  [snocVec C.head! 0, snocVec C.head! 2, snocVec C.head! 1] ++
  (hatCode C).map (fun v => snocVec v 1) ++
  (hatCode C).reverse.map (fun v => snocVec v 0) ++
  (hatCode C).map (fun v => snocVec v 2) ++
  [snocVec C.getLast! 2, snocVec C.getLast! 1, snocVec C.getLast! 0]

def Acode : (k : ℕ) → List (Fin k → ZMod 3)
  | 0 => []
  | 1 => []
  | 2 => [vec2 0 0, vec2 0 1, vec2 0 2, vec2 2 2, vec2 2 0, vec2 2 1, vec2 1 1, vec2 1 2, vec2 1 0]
  | k + 3 => stepA (Acode (k + 2))

def addBlock {k : ℕ} (v : Fin k → ZMod 3) (C : List (Fin k → ZMod 3)) : List (Fin k → ZMod 3) :=
  C.map (fun c => fun i => c i + v i)

def claim_1 : Prop :=
  ∀ n : ℕ, 3 ≤ n →
    (addBlock (2 • eVec (n - 1) 0) (Acode (n - 1))).head? = some (2 • eVec (n - 1) 0) ∧
    (addBlock (2 • eVec (n - 1) 0) (Acode (n - 1))).getLast? =
      some (2 • eVec (n - 1) 0 + eVec (n - 1) 0) ∧
    (2 • eVec (n - 1) 0 + eVec (n - 1) 0 : Fin (n - 1) → ZMod 3) = 0 ∧
    (addBlock (2 • eVec (n - 1) 0) (Acode (n - 1))).getLast? = some 0 ∧
    (Acode (n - 1)).head? = some 0

end Audit.A1998s3
