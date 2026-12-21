import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A9022

abbrev PrintedHVertex (r : Nat) := Fin (2 * r) × Fin 3

def printedHStep (r : Nat) (x y : PrintedHVertex r) : Prop :=
  (x.2 = 0 ∧ y.2 = 0 ∧ y.1.val = (x.1.val + 1) % (2 * r)) ∨
  (x.2 = 0 ∧ y.2 = 1 ∧ y.1 = x.1) ∨
  (x.2 = 1 ∧ y.2 = 2 ∧ y.1 = x.1) ∨
  (x.2 = 1 ∧ y.2 = 1 ∧ ∃ i : Nat, i < r ∧ x.1.val = 2 * i ∧ y.1.val = 2 * i + 1)

def printedHGraph (r : Nat) : SimpleGraph (PrintedHVertex r) :=
  SimpleGraph.fromRel (printedHStep r)

def printedHPGraph (r : Nat) : SimpleGraph (PrintedHVertex r) :=
  SimpleGraph.fromRel (fun x y =>
    printedHStep r x y ∧
    ¬ (x.2 = 0 ∧ y.2 = 0 ∧ ((x.1.val = 2 * r - 1 ∧ y.1.val = 0) ∨ (x.1.val = 0 ∧ y.1.val = 2 * r - 1))))

def printedColumnMember (r : Nat) (i : Fin r) (x : PrintedHVertex r) : Prop :=
  x.1.val = i.val ∨ x.1.val = (i.val + 1) % (2 * r)

def printedPackingColoring {V : Type} (G : SimpleGraph V) (k : Nat) (c : V → Fin k) : Prop :=
  (∀ color : Fin k, ∃ v : V, c v = color) ∧
  ∀ color : Fin k, ∀ u v : V, u ≠ v → c u = color → c v = color →
    ∀ L : Nat, L ≤ color.val + 1 → ¬ ∃ p : G.Walk u v, p.length = L

def printedHasPackingColoring {V : Type} (G : SimpleGraph V) (k : Nat) : Prop :=
  ∃ c : V → Fin k, printedPackingColoring G k c

def printedPackingChromaticEq {V : Type} (G : SimpleGraph V) (m : Nat) : Prop :=
  printedHasPackingColoring G m ∧
  ∀ k : Nat, k < m → ¬ printedHasPackingColoring G k

def printedColEq (f g : PrintedHVertex 3 → Fin 6) (i j : Fin 3) : Prop :=
  ∀ q : Fin 3,
    f (⟨i.val, by omega⟩, q) = g (⟨j.val, by omega⟩, q) ∧
    f (⟨(i.val + 1) % 6, by omega⟩, q) = g (⟨(j.val + 1) % 6, by omega⟩, q)

def printedCombine (f g : PrintedHVertex 3 → Fin 6) : PrintedHVertex 4 → Fin 6 :=
  fun x => if h : x.1.val < 6 then f (⟨x.1.val, h⟩, x.2) else g (⟨x.1.val - 2, by omega⟩, x.2)

def PrintedDVertex : Type :=
  {c : PrintedHVertex 3 → Fin 6 // printedPackingColoring (printedHPGraph 3) 6 c}

def printedDArc (f g : PrintedDVertex) : Prop :=
  printedColEq f.1 g.1 1 0 ∧ printedColEq f.1 g.1 2 1 ∧
  printedPackingColoring (printedHPGraph 4) 6 (printedCombine f.1 g.1)

def printedClosedWalkFrom {α : Type} (Arc : α → α → Prop) : α → α → List α → Prop
  | start, prev, [] => Arc prev start
  | start, prev, x :: xs => Arc prev x ∧ printedClosedWalkFrom Arc start x xs

def printedIsClosedWalk {α : Type} (Arc : α → α → Prop) (vs : List α) : Prop :=
  ∃ (first : α) (rest : List α), vs = first :: rest ∧ printedClosedWalkFrom Arc first first rest

def claim_1 : Prop :=
  ∀ r : Nat, 4 ≤ r →
    (printedHasPackingColoring (printedHGraph r) 6 ↔
      ∃ vs : List PrintedDVertex, vs.length = r - 2 ∧ printedIsClosedWalk printedDArc vs)

def claim_2 : Prop :=
  ∀ r : Nat, 2 ≤ r →
    ((Even r → printedPackingChromaticEq (printedHGraph r) 5) ∧
     (Odd r → printedPackingChromaticEq (printedHGraph r) 7))

end Audit.A9022
