import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A7326

def noWalkUpTo {V : Type} (G : SimpleGraph V) (u v : V) (s : Nat) : Prop :=
  ∀ L : Nat, L ≤ s → ¬ ∃ p : G.Walk u v, p.length = L

def IsPackingColoring {V : Type} (G : SimpleGraph V) (s : Nat → Nat) (k : Nat)
    (c : V → Fin k) : Prop :=
  ∀ i : Fin k, ∀ u v : V, u ≠ v → c u = i → c v = i → noWalkUpTo G u v (s (i.val + 1))

def HasPackingColoring {V : Type} (G : SimpleGraph V) (s : Nat → Nat) (k : Nat) : Prop :=
  ∃ c : V → Fin k, IsPackingColoring G s k c

def PackingChromaticEq {V : Type} (G : SimpleGraph V) (s : Nat → Nat) (m : Nat) : Prop :=
  HasPackingColoring G s m ∧ ∀ k : Nat, k < m → ¬ HasPackingColoring G s k

def packingSeq (d n : Nat) : Nat → Nat := fun i => d + (i - 1) / n

abbrev SWord := List (Fin 3)

def sierpStep : SWord → SWord → Prop
  | [], [] => False
  | a :: xs, b :: ys =>
      (a = b ∧ sierpStep xs ys) ∨
      (a ≠ b ∧ xs.length = ys.length ∧ (∀ x ∈ xs, x = b) ∧ (∀ y ∈ ys, y = a))
  | _, _ => False

def sierpGraph : SimpleGraph SWord := SimpleGraph.fromRel sierpStep

def SGraph (k : Nat) : SimpleGraph {w : SWord // w.length = k} :=
  SimpleGraph.induce {w : SWord | w.length = k} sierpGraph

def extreme (k : Nat) (i : Fin 3) : SWord := List.replicate k i

def TStep (k : Nat) (u v : {w : SWord // w.length = k}) : Prop :=
  sierpStep u.1 v.1 ∨
  (∃ i j : Fin 3, i ≠ j ∧ u.1 = extreme k i ∧ v.1 = extreme k j)

def TGraph (k : Nat) : SimpleGraph {w : SWord // w.length = k} :=
  SimpleGraph.fromRel (TStep k)

abbrev HVertex (r : Nat) := Fin (2 * r) × Fin 3

def HStep (r : Nat) (x y : HVertex r) : Prop :=
  (x.2 = 0 ∧ y.2 = 0 ∧ y.1.val = (x.1.val + 1) % (2 * r)) ∨
  (x.2 = 2 ∧ y.2 = 2 ∧ y.1.val = (x.1.val + 1) % (2 * r)) ∨
  (x.2 = 0 ∧ y.2 = 1 ∧ y.1 = x.1) ∨
  (x.2 = 1 ∧ y.2 = 2 ∧ y.1 = x.1) ∨
  (x.2 = 1 ∧ y.2 = 1 ∧ ∃ i : Nat, i < r ∧ x.1.val = 2 * i ∧ y.1.val = 2 * i + 1)

def HGraph (r : Nat) : SimpleGraph (HVertex r) := SimpleGraph.fromRel (HStep r)

def HPStep (r : Nat) (x y : HVertex r) : Prop :=
  HStep r x y ∧
  ¬ (x.2 = 0 ∧ y.2 = 0 ∧ ((x.1.val = 2 * r - 1 ∧ y.1.val = 0) ∨ (x.1.val = 0 ∧ y.1.val = 2 * r - 1))) ∧
  ¬ (x.2 = 2 ∧ y.2 = 2 ∧ ((x.1.val = 2 * r - 1 ∧ y.1.val = 0) ∨ (x.1.val = 0 ∧ y.1.val = 2 * r - 1)))

def HPGraph (r : Nat) : SimpleGraph (HVertex r) := SimpleGraph.fromRel (HPStep r)

def ColEq (f g : HVertex 3 → Fin 6) (i j : Fin 3) : Prop :=
  ∀ t : Fin 2, ∀ q : Fin 3,
    f (⟨2 * i.val + t.val, by omega⟩, q) = g (⟨2 * j.val + t.val, by omega⟩, q)

def combine (f g : HVertex 3 → Fin 6) : HVertex 4 → Fin 6 :=
  fun x =>
    if h : x.1.val < 6 then f (⟨x.1.val, h⟩, x.2)
    else g (⟨x.1.val - 2, by omega⟩, x.2)

def DVertex : Type :=
  {c : HVertex 3 → Fin 6 // IsPackingColoring (HPGraph 3) (packingSeq 1 1) 6 c}

def DArc (f g : DVertex) : Prop :=
  ColEq f.1 g.1 1 0 ∧ ColEq f.1 g.1 2 1 ∧
  IsPackingColoring (HPGraph 4) (packingSeq 1 1) 6 (combine f.1 g.1)

def ClosedWalkFrom {α : Type} (Arc : α → α → Prop) : α → α → List α → Prop
  | start, prev, [] => Arc prev start
  | start, prev, x :: xs => Arc prev x ∧ ClosedWalkFrom Arc start x xs

def IsClosedWalk {α : Type} (Arc : α → α → Prop) (vs : List α) : Prop :=
  ∃ (first : α) (rest : List α), vs = first :: rest ∧ ClosedWalkFrom Arc first first rest

def claim_1 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) (d n l m : Nat),
    1 ≤ l → l ≤ n →
    PackingChromaticEq G (packingSeq d l) m →
    m ≤ n →
    PackingChromaticEq G (packingSeq d n) m

def claim_2 : Prop :=
  ∀ (k l b n d : Nat), 1 ≤ n → 1 ≤ d → l ≤ k →
    HasPackingColoring (TGraph l) (packingSeq n d) b →
    d + (b - 1) / n ≤ 2 ^ l →
    HasPackingColoring (SGraph k) (packingSeq d n) b

def claim_3 : Prop :=
  ∀ k : Nat, 5 ≤ k → PackingChromaticEq (SGraph k) (packingSeq 1 1) 8

def claim_4 : Prop :=
  ∀ k n : Nat, 2 ≤ k → 2 ≤ n →
    ((3 ≤ k ∧ n = 2 → PackingChromaticEq (SGraph k) (packingSeq 1 n) 4) ∧
     (¬ (3 ≤ k ∧ n = 2) → PackingChromaticEq (SGraph k) (packingSeq 1 n) 3))

def claim_5 : Prop :=
  (∀ k : Nat, 6 ≤ k →
    HasPackingColoring (SGraph k) (packingSeq 2 2) 8 ∧
    ¬ HasPackingColoring (SGraph k) (packingSeq 2 2) 6) ∧
  PackingChromaticEq (SGraph 2) (packingSeq 2 2) 6 ∧
  (∀ k : Nat, 3 ≤ k → k ≤ 5 → PackingChromaticEq (SGraph k) (packingSeq 2 2) 7)

def claim_6 : Prop :=
  (∀ k : Nat, (k = 2 ∨ k = 3) → PackingChromaticEq (SGraph k) (packingSeq 2 3) 5) ∧
  (∀ k : Nat, 4 ≤ k → PackingChromaticEq (SGraph k) (packingSeq 2 3) 6)

def claim_7 : Prop :=
  ∀ r : Nat, 4 ≤ r →
    (HasPackingColoring (HGraph r) (packingSeq 1 1) 6 ↔
     ∃ vs : List DVertex, vs.length = r - 2 ∧ IsClosedWalk DArc vs)

def claim_8 : Prop :=
  ∀ r : Nat, 2 ≤ r →
    ((Even r → PackingChromaticEq (HGraph r) (packingSeq 1 1) 5) ∧
     (Odd r → PackingChromaticEq (HGraph r) (packingSeq 1 1) 7))

end Audit.A7326
