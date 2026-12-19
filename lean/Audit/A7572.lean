import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A7572

open scoped Classical
open Set

abbrev ZPoint (n : ℕ) := Fin n → ℤ
abbrev Vect (n : ℕ) := Fin n → ℝ
abbrev LinearRow (n : ℕ) := Vect n →L[ℝ] ℝ

def realPt {n : ℕ} (x : ZPoint n) : Vect n := fun i => (x i : ℝ)

def solutions {n m : ℕ} (A : Fin m → LinearRow n) (b : Fin m → ℝ)
    (S : Finset (Fin m)) : Set (ZPoint n) :=
  {z | ∀ i ∈ S, A i (realPt z) ≤ b i}

def admissible (n k c : ℕ) : Prop :=
  ∀ (m : ℕ) (A : Fin m → LinearRow n) (b : Fin m → ℝ) (Z : Finset (ZPoint n)),
    Z.card = k → solutions A b Finset.univ = ↑Z →
      ∃ S : Finset (Fin m), S.card ≤ c ∧ solutions A b S = ↑Z

def claim_1 : Prop :=
  ∀ n k : ℕ, ∃ c : ℕ, IsLeast {u | admissible n k u} c ∧
    let t := (2*(k+1)+2)/3
    c + 2*t ≤ t*2^n + 2

def facetsWitness (n m : ℕ) : Prop :=
  ∃ (A : Fin m → LinearRow n) (b : Fin m → ℝ),
    Bornology.IsBounded {x : Vect n | ∀ i, A i x ≤ b i} ∧
    (∀ i, A i ≠ 0) ∧
    (∃! z : ZPoint n, ∀ i, A i (realPt z) < b i) ∧
    (∀ i, ∃! z : ZPoint n, A i (realPt z) = b i ∧ ∀ j, j ≠ i → A j (realPt z) < b j) ∧
    (∀ i, ∃ z : ZPoint n, b i ≤ A i (realPt z) ∧ ∀ j, j ≠ i → A j (realPt z) < b j)

def claim_2 : Prop :=
  ∀ n : ℕ, facetsWitness n (2*(2^n-1)) ∧
    IsLeast {u | admissible n 1 u} (2*(2^n-1))

def supported {n : ℕ} (X : Finset (ZPoint n)) : Prop :=
  ∀ x ∈ X, ∃ f : LinearRow n, ∀ y ∈ X, y ≠ x → f (realPt y) < f (realPt x)

def inHull {n : ℕ} (X : Finset (ZPoint n)) (z : ZPoint n) : Prop :=
  realPt z ∈ convexHull ℝ (realPt '' (X : Set (ZPoint n)))

def additional {n : ℕ} (X : Finset (ZPoint n)) (r : ℕ) : Prop :=
  ∃ Y : Finset (ZPoint n), r ≤ Y.card ∧ ∀ z ∈ Y, inHull X z ∧ z ∉ X

def claim_3 : Prop :=
  ∀ (n : ℕ) (X : Finset (ZPoint n)), 2^n+1 ≤ X.card → supported X →
    ∃ z, inHull X z ∧ z ∉ X

def claim_4 : Prop :=
  ∀ (n : ℕ) (X : Finset (ZPoint n)) (z : ZPoint n),
    supported X → inHull X z → z ∉ X →
    ∃ A B : Finset (ZPoint n), Disjoint A B ∧ A ∪ B = X ∧
      supported (insert z A) ∧ supported (insert z B)

def claim_5 : Prop :=
  ∀ (n : ℕ) (X : Finset (ZPoint n)) (u v : ZPoint n),
    supported X → inHull X u → inHull X v → u ∉ X → v ∉ X → u ≠ v →
    ∃ A B : Finset (ZPoint n), A ⊆ X ∧ B ⊆ X ∧ Disjoint A B ∧
      X.card ≤ A.card + B.card + 2 ∧
      supported (insert u (insert v A)) ∧ supported (insert u (insert v B))

def claim_6 : Prop :=
  ∀ (n k : ℕ), 2 ≤ n → ∀ X : Finset (ZPoint n), supported X →
    k*2^n+3 ≤ X.card+2*k → additional X (3*k/2)

def claim_7 : Prop :=
  ∀ (n k : ℕ), 2 ≤ n → ∀ X : Finset (ZPoint n),
    (∀ x ∈ X, ¬inHull (X.erase x) x) →
    k*2^n+3 ≤ X.card+2*k → additional X (3*k/2)

-- Each unsigned row is indexed by its selection set. Singleton sets give (9) and (10).
noncomputable def coefficient {n : ℕ} (S : Finset (Fin n)) (i : Fin n) : ℝ :=
  if h : S.Nonempty then
    let j := S.min' h
    if S.card = 1 then
      if i = j then 1 else if i < j then 1/(2:ℝ)^(i.val+1) else 1/(2:ℝ)^i.val
    else if i = j then -1/(S.card : ℝ)
      else if i ∈ S then 1/(S.card : ℝ) else -1/(S.card : ℝ)^n
  else 0

abbrev Rows (n : ℕ) := {S : Finset (Fin n) // S.Nonempty} × Bool

noncomputable def rowAt {n : ℕ} (p : Rows n) (y : ZPoint n) : ℝ :=
  let v := ∑ i : Fin n, coefficient p.1.val i * (y i : ℝ)
  if p.2 then v else -v

def feasible {n : ℕ} (y : ZPoint n) : Prop := ∀ p, rowAt p y ≤ 1

def claim_8 : Prop :=
  ∀ (n : ℕ) (y : ZPoint n), (∃ i, 2 ≤ |y i|) → ¬ feasible y

def claim_9 : Prop :=
  ∀ (n : ℕ) (y : ZPoint n), (∀ i, y i = -1 ∨ y i = 0 ∨ y i = 1) →
    (feasible y ↔ y = 0 ∨ ∃ j, (∀ i, i < j → y i = 0) ∧
      ((y j = 1 ∧ ∀ i, j < i → y i = -1 ∨ y i = 0) ∨
       (y j = -1 ∧ ∀ i, j < i → y i = 1 ∨ y i = 0)))

def claim_10 : Prop :=
  ∀ (n : ℕ) (p : Rows n), ∃ z : ZPoint n,
    1 ≤ rowAt p z ∧ ∀ q, q ≠ p → rowAt q z < 1

def exceeds {α : Type} (Y : Set α) (k : ℕ) : Prop :=
  ∃ W : Finset α, k < W.card ∧ (W : Set α) ⊆ Y

def claim_11 : Prop :=
  ∀ n k : ℕ, ∃ c : ℕ, ∀ (m : ℕ) (A : Fin m → LinearRow n) (b : Fin m → ℝ),
    (∀ S : Finset (Fin m), S.card = c → exceeds (solutions A b S) k) →
    exceeds (solutions A b Finset.univ) k

def common {n : ℕ} {ι : Type} (X : ι → Set (Vect n)) (I : Set ι) : Set (ZPoint n) :=
  {z | ∀ i ∈ I, realPt z ∈ X i}

def claim_12 : Prop :=
  ∀ (n k : ℕ) (ι : Type) [Infinite ι] (X : ι → Set (Vect n)) (Z : Finset (ZPoint n)),
    (∀ i, Convex ℝ (X i)) → (∃ i, Bornology.IsBounded (X i)) → Z.card = k →
    common X Set.univ = ↑Z → ∃ I : Finset ι, common X ↑I = ↑Z

def claim_13 : Prop :=
  ∀ n k : ℕ, 0 < n → 0 < k → ∃ c : ℕ,
    ∀ (ι : Type) (X : ι → Set (Vect n)) (Z : Finset (ZPoint n)),
      (∀ i, Convex ℝ (X i) ∧ IsClosed (X i)) → (∃ i, Bornology.IsBounded (X i)) →
      Z.card = k → common X Set.univ = ↑Z →
      ∃ I : Finset ι, I.card ≤ c ∧ common X ↑I = ↑Z

-- A fixed total ordering refines the objective and breaks ties for all subproblems.
def ranked {n m : ℕ} (A : Fin m → LinearRow n) (b : Fin m → ℝ) (c : LinearRow n)
    (l : ℕ) (r : ZPoint n → ZPoint n → Prop)
    (best : Finset (Fin m) → Finset (ZPoint n)) : Prop :=
  IsLinearOrder (ZPoint n) r ∧
  (∀ x y, c (realPt x) < c (realPt y) → r x y) ∧
  ∀ G, ((best G).card = l ∧ (↑(best G) : Set (ZPoint n)) ⊆ solutions A b G ∧
    (∀ x ∈ best G, ∀ y ∈ solutions A b G, y ∉ best G → r x y)) ∨
    (best G = ∅ ∧ ¬exceeds (solutions A b G) (l-1))

noncomputable def violators {n m : ℕ} (A : Fin m → LinearRow n) (b : Fin m → ℝ)
    (best : Finset (Fin m) → Finset (ZPoint n)) (G : Finset (Fin m)) : Finset (Fin m) :=
  Finset.univ.filter (fun i => ∃ x ∈ best G, b i < A i (realPt x))

def claim_14 : Prop :=
  ∀ (n m l : ℕ), 0 < l → ∀ (A : Fin m → LinearRow n) (b : Fin m → ℝ) (c : LinearRow n)
    (r : ZPoint n → ZPoint n → Prop) (best : Finset (Fin m) → Finset (ZPoint n)),
    ranked A b c l r best →
    (∀ G, Disjoint G (violators A b best G)) ∧
    ∀ F G, F ⊆ G → Disjoint G (violators A b best F) →
      violators A b best G = violators A b best F

def claim_15 : Prop :=
  ∀ (n m l : ℕ), 0 < l → ∀ (A : Fin m → LinearRow n) (b : Fin m → ℝ) (c : LinearRow n)
    (r : ZPoint n → ZPoint n → Prop) (best : Finset (Fin m) → Finset (ZPoint n)),
    ranked A b c l r best → ∀ u : ℕ, IsLeast {d | admissible n l d} u →
    ∀ B : Finset (Fin m),
      (∀ F : Finset (Fin m), F ⊂ B → ¬Disjoint B (violators A b best F)) → B.card ≤ u

end Audit.A7572
