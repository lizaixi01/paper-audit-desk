import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3262s10

open scoped Classical
structure QuiverInfo where
  V : Type
  A : Type
  src : A → V
  dst : A → V

def stepSource (Q : QuiverInfo) (a : Q.A × Bool) : Q.V :=
  if a.2 then Q.src a.1 else Q.dst a.1

def stepTarget (Q : QuiverInfo) (a : Q.A × Bool) : Q.V :=
  if a.2 then Q.dst a.1 else Q.src a.1

def walk (Q : QuiverInfo) : Q.V → Q.V → List (Q.A × Bool) → Prop
  | x,y,[] => x=y
  | x,y,a::p => stepSource Q a=x ∧ walk Q (stepTarget Q a) y p

def directedPath (Q : QuiverInfo) : Q.V → Q.V → List Q.A → Prop
  | x,y,[] => x=y
  | x,y,a::p => Q.src a=x ∧ directedPath Q (Q.dst a) y p

noncomputable def weight (Q : QuiverInfo) (C : Set Q.A) (a : Q.A) : ℤ :=
  open Classical in if a∈C then 1 else 0

noncomputable def walkGrade (Q : QuiverInfo) (C : Set Q.A) (p : List (Q.A × Bool)) : ℤ :=
  (p.map (fun a => if a.2 then weight Q C a.1 else -weight Q C a.1)).sum

noncomputable def cycleGrade (Q : QuiverInfo) (C : Set Q.A) (p : List Q.A) : ℕ :=
  open Classical in (p.map (fun a => if a∈C then 1 else 0)).sum

noncomputable def cover (Q : QuiverInfo) (C : Set Q.A) : QuiverInfo where
  V := Q.V × ℤ
  A := Q.A × ℤ
  src := fun al => (Q.src al.1,al.2)
  dst := fun al => (Q.dst al.1,al.2-weight Q C al.1)

def shift {Q : QuiverInfo} (i : ℤ) (x : Q.V × ℤ) : Q.V × ℤ := (x.1,x.2+i)

def compatible (Q : QuiverInfo) (C D : Set Q.A) : Prop :=
  ∀ x p, walk Q x x p → walkGrade Q C p=walkGrade Q D p

def enough (Q : QuiverInfo) (C : Set Q.A) : Prop :=
  ∀ a : Q.A, ∃ D : Set Q.A, compatible Q D C ∧ a∈D

def sufficientlyCyclic (Q : QuiverInfo) (C : Set Q.A) : Prop :=
  ∀ a : Q.A, ∃ x : Q.V, ∃ p : List Q.A, 2 ≤ p.length ∧
    directedPath Q x x p ∧ a∈p ∧ cycleGrade Q C p ≤ 1

def strictSource (Q : QuiverInfo) (C : Set Q.A) (x : Q.V) : Prop :=
  (∀ a, Q.dst a=x → a∈C) ∧ (∀ a, Q.src a=x → a∉C)

def strictSink (Q : QuiverInfo) (C : Set Q.A) (x : Q.V) : Prop :=
  (∀ a, Q.src a=x → a∈C) ∧ (∀ a, Q.dst a=x → a∉C)

def cutMutation (Q : QuiverInfo) (C D : Set Q.A) : Prop :=
  (∃ x, strictSource Q C x ∧ D=(C \ {a | Q.dst a=x}) ∪ {a | Q.src a=x}) ∨
  (∃ x, strictSink Q C x ∧ D=(C \ {a | Q.src a=x}) ∪ {a | Q.dst a=x})

def slice (Q : QuiverInfo) (C : Set Q.A) (S : Set (Q.V × ℤ)) : Prop :=
  (∀ x : Q.V, ∃! l : ℤ, (x,l)∈S) ∧
    ∀ a : (cover Q C).A, (cover Q C).src a∈S →
      (cover Q C).dst a∈S ∨ shift 1 ((cover Q C).dst a)∈S

def sliceSource (Q : QuiverInfo) (C : Set Q.A) (S : Set (Q.V × ℤ)) (x : Q.V × ℤ) : Prop :=
  x∈S ∧ (∀ a : (cover Q C).A, (cover Q C).dst a=x → (cover Q C).src a∉S) ∧
    (∀ a : (cover Q C).A, (cover Q C).src a=x → (cover Q C).dst a∈S)

def sliceSink (Q : QuiverInfo) (C : Set Q.A) (S : Set (Q.V × ℤ)) (x : Q.V × ℤ) : Prop :=
  x∈S ∧ (∀ a : (cover Q C).A, (cover Q C).src a=x → (cover Q C).dst a∉S) ∧
    (∀ a : (cover Q C).A, (cover Q C).dst a=x → (cover Q C).src a∈S)

def sliceMutation (Q : QuiverInfo) (C : Set Q.A) (S T : Set (Q.V × ℤ)) : Prop :=
  (∃ x, sliceSource Q C S x ∧ T=(S \ {x}) ∪ {shift (-1) x}) ∨
  (∃ x, sliceSink Q C S x ∧ T=(S \ {x}) ∪ {shift 1 x})

set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  ∀ (Q : QuiverInfo) (C : Set Q.A), sufficientlyCyclic Q C → enough Q C →
    (∀ S T : Set (Q.V × ℤ), slice Q C S → slice Q C T →
      Relation.ReflTransGen (sliceMutation Q C) S T) ∧
    (∀ D E : Set Q.A, compatible Q D C → compatible Q E C →
      Relation.ReflTransGen (cutMutation Q) D E)

end Audit.A3262s10
