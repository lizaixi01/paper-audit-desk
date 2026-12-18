import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3636s31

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

def signedCycle {n : ℕ} (A : SignedMatrix (Fin n)) (r : ℕ) : Prop :=
  3 ≤ n ∧ r ≤ n ∧ signedGraph A ∧ negatives A = r ∧
    ∀ u v, |A u v| = nextEntry u v + nextEntry v u +
        (if u.val = 0 ∧ v.val+1=n then 1 else 0) +
        (if v.val = 0 ∧ u.val+1=n then 1 else 0)
noncomputable def cycleCos {n : ℕ} (r : ℕ) (i : Fin n) : ℝ :=
  Real.cos ((2*oneBased i-(r%2:ℕ))*Real.pi/(n:ℝ))
noncomputable def doublePathCos {n : ℕ} (i : Fin n) : ℝ :=
  Real.cos (2*oneBased i*Real.pi/(n:ℝ))

set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  ∀ (m n r s : ℕ) (A : SignedMatrix (Fin m)) (B : SignedMatrix (Fin n)),
    2 ≤ n → signedCycle A r → signedPath B s →
    let y := fun p : Fin m × Fin n => 2*(cycleCos r p.1-doublePathCos p.2-1)
    (∀ p, (finalPair p ∧ Even r → y p = 2) ∧ (¬ (finalPair p ∧ Even r) → y p < 2)) ∧
    ∀ (E : Type) [Fintype E] [DecidableEq E] (H : Matrix (Fin m × Fin n) E ℝ),
      incidence (cartesian A B) H →
      energy (lineAdj H) = 2*(∑ i : Fin m, ∑ j : Fin n, |1-cycleCos r i+doublePathCos j|)+2*(m:ℝ)*((n:ℝ)-1) ∧
      spectrum (lineAdj H) = multisetValues y + Multiset.replicate (m*(n-1)) 2

end Audit.A3636s31
