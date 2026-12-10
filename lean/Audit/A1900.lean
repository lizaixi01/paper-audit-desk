import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod

set_option autoImplicit false

namespace Audit.A1900

abbrev Triple := Int × Int × Int
abbrev CobraMode (m : Nat) := Fin 4 ⊕ (Fin 3 × Fin m)
abbrev CobraVertex (m : Nat) := Bool × CobraMode m

def dotTriple (a b : Triple) : Int :=
  a.1*b.1 + a.2.1*b.2.1 + a.2.2*b.2.2

def fullHead (i : Fin 4) : Triple :=
  match i.val with
  | 0 => (1,1,1)
  | 1 => (1,-1,-1)
  | 2 => (-1,1,-1)
  | _ => (-1,-1,1)

def snakeHead (i : Fin 3) : Triple :=
  match i.val with
  | 0 => (1,-1,0)
  | 1 => (0,1,-1)
  | _ => (-1,0,1)

def headPart {m : Nat} : CobraMode m → Triple
  | .inl i => fullHead i
  | .inr (i,_) => snakeHead i

def commonTail {m : Nat} : CobraMode m → CobraMode m → Int
  | .inr (_,a),.inr (_,b) => if a = b then 1 else 0
  | _,_ => 0

def cobraDot {m : Nat} (a b : CobraVertex m) : Int :=
  if a.1 = b.1 then dotTriple (headPart a.2) (headPart b.2) + commonTail a.2 b.2
  else -commonTail a.2 b.2

def safeDot (v : Int) : Prop := v ≠ 1 ∧ v ≠ -3 ∧ v ≠ 3

def claim_1 : Prop :=
  ∀ m : Nat, Fintype.card (CobraVertex m) = 6*(m+6)-28 ∧
    (∀ a : CobraVertex m, cobraDot a a = 3) ∧
    (∀ a b : CobraVertex m, a ≠ b → safeDot (cobraDot a b))

end Audit.A1900
