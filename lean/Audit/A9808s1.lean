import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Analysis.SpecialFunctions.Pow.Real

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A9808s1

open Set
variable {L : Type} [Lattice L]

def betweenPt (p q : ℝ × ℝ) (t : ℝ) : ℝ × ℝ :=
  ((1-t)*p.1 + t*q.1, (1-t)*p.2 + t*q.2)

def link (A : Set L) (x y : L) : Prop :=
  x ∈ A ∧ y ∈ A ∧ x < y ∧ ∀ z ∈ A, x < z → z < y → False

def flat (A : Set L) : Prop :=
  ∃ P : L → ℝ × ℝ, InjOn P A ∧
  (∀ a b, link A a b → (P a).2 < (P b).2) ∧
  (∀ a b, link A a b → ∀ x ∈ A, ∀ t : ℝ, 0 < t → t < 1 →
    betweenPt (P a) (P b) t ≠ P x) ∧
  (∀ a b c d, link A a b → link A c d → (a,b) ≠ (c,d) →
    ∀ s t : ℝ, 0 < s → s < 1 → 0 < t → t < 1 →
      betweenPt (P a) (P b) s ≠ betweenPt (P c) (P d) t)

def bi (A : Set L) (q : L) : Prop :=
  q ∈ A ∧ ∀ x ∈ A, ∀ y ∈ A, (q = x ⊔ y ∨ q = x ⊓ y) → q = x ∨ q = y

abbrev Grid (a b : ℕ) := Fin (a+1) × Fin (b+1)

variable {a b : ℕ}

def loc (p : Grid a b) : ℝ × ℝ :=
  ((p.2.val : ℝ) - p.1.val, (p.1.val : ℝ) + p.2.val)

def border (left : Bool) (A : Set (Grid a b)) (p : Grid a b) : Prop :=
  ∀ u v, link A u v → ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
    let c := betweenPt (loc u) (loc v) t
    c.2 = (loc p).2 → if left then (loc p).1 ≤ c.1 else c.1 ≤ (loc p).1

def removeAt (left : Bool) (A B : Set (Grid a b)) : Prop :=
  ∃ p, bi A p ∧ border left A p ∧ B = A \ {p}

def afterCut (left : Bool) (A : Set (Grid a b)) : Prop :=
  let p : Grid a b := if left then (Fin.last a,0) else (0,Fin.last b)
  A = univ ∨
    (removeAt left univ (univ \ {p}) ∧
     Relation.ReflTransGen (removeAt left) (univ \ {p}) A)

def claim_1 : Prop :=
  ∀ (K : Type) [DistribLattice K] [Finite K] [Nontrivial K],
    flat (univ : Set K) →
      ∃ (a b : ℕ) (A B : Set (Grid a b)), afterCut true A ∧ afterCut false B ∧
        ∃ f : K → Grid a b,
          range f = A ∩ B ∧ ∀ x y : K, f x ≤ f y ↔ x ≤ y

end Audit.A9808s1
