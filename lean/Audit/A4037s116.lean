import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4037s116

abbrev Packed := ℕ × ℕ

-- The low and high binary components of each symbol, in column order.
def pack : List ℕ → Packed
  | [] => (0,0)
  | c :: cs =>
    let rest := pack cs
    (c % 2 + 2*rest.1, c / 2 + 2*rest.2)

def plus (u v : Packed) : Packed := (u.1 ^^^ v.1, u.2 ^^^ v.2)

def mulOmega (u : Packed) : Packed := (u.2, u.1 ^^^ u.2)

def parity : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k+1, a => a % 2 ^^^ parity k (a / 2)

def symbolWeight : ℕ → Packed → ℕ
  | 0, _ => 0
  | k+1, (a,b) =>
    (if a%2=0 ∧ b%2=0 then 0 else 1) + symbolWeight k (a/2,b/2)

def span (rows : List Packed) : List Packed :=
  rows.foldl (fun C w => C ++ C.map (plus w)) [(0,0)]

def baseRows : List Packed := [[0,1,1,1,1],[1,0,1,2,3]].map pack

def C₂ : List Packed := span (baseRows ++ baseRows.map mulOmega)

def multiplyX3 (a : ℕ) : ℕ :=
  (a <<< 1) % 2^3 ^^^ (if (a >>> (3-1)) % 2 = 1 then 3 else 0)

def simplexWord (m : ℕ) (f : ℕ → ℕ) (a c : ℕ) : Packed :=
  pack ((List.range (2^m)).map fun i =>
    let u := parity m (a &&& i) ^^^ (c%2)
    let v := parity m (f a &&& i) ^^^ (c/2)
    u+2*v)

def C₃ : List Packed :=
  (List.range (2^3)).flatMap fun a =>
    (List.range 4).map fun c => simplexWord 3 multiplyX3 a c

def fixedPointFreeMap (m : ℕ) (f : ℕ → ℕ) : Prop :=
  (∀ a : Fin (2^m), f a.val < 2^m) ∧
  (∀ a b : Fin (2^m), f (a.val ^^^ b.val) = (f a.val ^^^ f b.val)) ∧
  (∀ a b : Fin (2^m), f a.val = f b.val → a = b) ∧
  (∀ a : Fin (2^m), f a.val = a.val → a.val = 0)

def quotientIdentification (C : List Packed) (m : ℕ) (φ : Packed → ℕ) : Prop :=
  (∀ w ∈ C, φ w < 2^m) ∧
  (∀ a : Fin (2^m), ∃! w, w ∈ C ∧ φ w = a.val) ∧
  (∀ w v, w ∈ C → v ∈ C → φ (plus w v) = (φ w ^^^ φ v))

def concatenate (n : ℕ) (u v : Packed) : Packed :=
  (u.1 ||| (v.1 <<< n), u.2 ||| (v.2 <<< n))

def extendCode (m n : ℕ) (C : List Packed) (f : ℕ → ℕ) (φ : Packed → ℕ) : List Packed :=
  C.flatMap fun v =>
    (List.range 4).map fun c => concatenate n v (simplexWord m f (φ v) c)

inductive Extended : ℕ → ℕ → List Packed → Prop
  | orderTwo : Extended 2 5 C₂
  | orderThree : Extended 3 8 C₃
  | extend (m n : ℕ) (C : List Packed) (f : ℕ → ℕ) (φ : Packed → ℕ)
      (hm : 3 < m) (prev : Extended (m-2) n C)
      (hMap : fixedPointFreeMap m f) (hIso : quotientIdentification C m φ) :
      Extended m (n+2^m) (extendCode m n C f φ)

def enumerator (n : ℕ) (C : List Packed) (x y : ℚ) : ℚ :=
  (C.eraseDups.map (fun w => x^(n-symbolWeight n w)*y^(symbolWeight n w))).sum

def printed (m n : ℕ) (x y : ℚ) : ℚ :=
  if m%2=0 then x^n +(2^(m+2)-1)*x^(n-2^m)*y^(2^m)
  else x^n +(2^(m+2)-2^m)*x^(n-2^m+2)*y^(2^m-2)+(2^m-1)*x^(n-2^m)*y^(2^m)

set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  ∀ m n : ℕ, ∀ C : List Packed, Extended m n C → ∀ x y : ℚ,
    enumerator n C x y = printed m n x y

end Audit.A4037s116
