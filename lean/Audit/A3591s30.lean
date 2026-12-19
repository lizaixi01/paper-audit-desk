import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3591s30

open Matrix
open scoped BigOperators Kronecker Classical

abbrev SignedMatrix (V : Type) := Matrix V V ℝ

def signedEntry (x : ℝ) : Prop := x = 0 ∨ x = 1 ∨ x = -1
def signedGraph {V : Type} (A : SignedMatrix V) : Prop :=
  (∀ i, A i i = 0) ∧ (∀ i j, A i j = A j i) ∧ ∀ i j, signedEntry (A i j)

noncomputable def negatives {V : Type} [Fintype V] (A : SignedMatrix V) : ℝ :=
  (∑ i, ∑ j, if A i j = -1 then (1:ℝ) else 0)/2
noncomputable def nextEntry {n : ℕ} (u v : Fin n) : ℝ :=
  if u.val + 1 = v.val then 1 else 0

def signedPath {n : ℕ} (A : SignedMatrix (Fin n)) (r : ℕ) : Prop :=
  0 < n ∧ r ≤ n-1 ∧ signedGraph A ∧ negatives A = r ∧
  ∀ u v, |A u v| = nextEntry u v + nextEntry v u

noncomputable def cartesian {V W : Type} [DecidableEq V] [DecidableEq W]
    (A : SignedMatrix V) (B : SignedMatrix W) : SignedMatrix (V×W) :=
  Matrix.of fun x y => if x.1 = y.1 then B x.2 y.2 else if x.2 = y.2 then A x.1 y.1 else 0

noncomputable def spectrum {V : Type} [Fintype V] [DecidableEq V] (A : SignedMatrix V) :=
  A.charpoly.roots
noncomputable def energy {V : Type} [Fintype V] [DecidableEq V] (A : SignedMatrix V) : ℝ :=
  ((spectrum A).map fun t => |t|).sum
noncomputable def multisetValues {V : Type} [Fintype V] (f : V → ℝ) :=
  Finset.univ.val.map f
def oneBased {n : ℕ} (i : Fin n) : ℝ := (i.val:ℝ)+1
def finalPair {m n : ℕ} (p : Fin m × Fin n) : Prop :=
  p.1.val+1=m ∧ p.2.val+1=n

def incidence {V E : Type} [Fintype V] [Fintype E]
    (A : SignedMatrix V) (H : Matrix V E ℝ) : Prop :=
  signedGraph A ∧ (∀ i e, signedEntry (H i e)) ∧ (∀ e, ∑ i, |H i e|=2) ∧
    ∀ i j, i ≠ j → (∑ e, |H i e| * |H j e|)=|A i j| ∧
      ∀ e, H i e ≠ 0 → H j e ≠ 0 → H i e*H j e = -A i j
noncomputable def lineAdj {V E : Type} [Fintype V] [DecidableEq E] (H : Matrix V E ℝ) :=
  Matrix.of fun e f => if e=f then 0 else -(∑ i, H i e*H i f)

noncomputable def pathCos {n : ℕ} (i : Fin n) : ℝ :=
  Real.cos (Real.pi * oneBased i / (n:ℝ))

set_option maxHeartbeats 100000 in
set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  ∀ (m n r s : ℕ) (A : SignedMatrix (Fin m)) (B : SignedMatrix (Fin n)),
    2 ≤ m → 2 ≤ n → signedPath A r → signedPath B s →
    let y := fun p : Fin m × Fin n => 2-2*(pathCos p.1+pathCos p.2)
    (∀ p, (finalPair p → y p = 2) ∧ (¬ (finalPair p) → y p < 2)) ∧
    ∀ (E : Type) [Fintype E] [DecidableEq E] (H : Matrix (Fin m × Fin n) E ℝ),
      incidence (cartesian A B) H →
      energy (lineAdj H) = 2*(∑ i : Fin m, ∑ j : Fin n, |-1+pathCos i+pathCos j|)+2*((m:ℝ)-1)*((n:ℝ)-1)-2 ∧
      spectrum (lineAdj H) = multisetValues y + Multiset.replicate ((m-1)*(n-1)-1) 2

end Audit.A3591s30
