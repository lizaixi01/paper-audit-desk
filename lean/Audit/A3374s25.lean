import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3374s25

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

noncomputable def degree {V : Type} [Fintype V] (A : SignedMatrix V) (u : V) : ℝ :=
  ∑ v, |A u v|
noncomputable def laplacian {V : Type} [Fintype V] [DecidableEq V] (A : SignedMatrix V) :=
  Matrix.diagonal (degree A) - A
noncomputable def lapEnergy {V : Type} [Fintype V] [DecidableEq V] (A : SignedMatrix V) : ℝ :=
  ((spectrum (laplacian A)).map fun t => |t-(∑ u, degree A u)/(Fintype.card V:ℝ)|).sum

noncomputable def pathCos {n : ℕ} (i : Fin n) : ℝ :=
  Real.cos (Real.pi * oneBased i / (n:ℝ))

def simpleClosed {V : Type} (A : SignedMatrix V) (n : ℕ) (v : ℕ → V) : Prop :=
  3 ≤ n ∧ v n = v 0 ∧ Set.InjOn v (Set.Iio n) ∧
    ∀ i < n, A (v i) (v (i+1)) ≠ 0
def balanced {V : Type} (A : SignedMatrix V) : Prop :=
  ∀ n v, simpleClosed A n v → (∏ i ∈ Finset.range n, A (v i) (v (i+1))) = 1
noncomputable def adjPathCos {n : ℕ} (i : Fin n) : ℝ :=
  Real.cos (Real.pi*oneBased i/((n:ℝ)+1))


noncomputable def endpoint {m : ℕ} : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.diagonal fun i => (if i.val=0 then 1 else 0) + (if i.val+1=m then 1 else 0)

set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  ∀ (m n r s : ℕ) (A : SignedMatrix (Fin m)) (B : SignedMatrix (Fin n)),
    signedPath A r → signedPath B s →
    let G := cartesian A B
    let y := fun p : Fin m × Fin n => 2*(2+pathCos p.1+pathCos p.2)
    balanced G ∧
    G = A ⊗ₖ (1:SignedMatrix (Fin n)) + (1:SignedMatrix (Fin m)) ⊗ₖ B ∧
    (∀ h : n=m,
      laplacian G = (4:ℝ) • (1:SignedMatrix (Fin m × Fin n)) -
        ((Matrix.of (fun i j => B (Fin.cast h.symm i) (Fin.cast h.symm j)) : SignedMatrix (Fin m)) + endpoint) ⊗ₖ (1:SignedMatrix (Fin n)) -
        (1:SignedMatrix (Fin m)) ⊗ₖ (B + endpoint)) ∧
    spectrum G = multisetValues (fun p : Fin m × Fin n => 2*(adjPathCos p.1+adjPathCos p.2)) ∧
    energy G = 2*(∑ i : Fin m, ∑ j : Fin n, |adjPathCos i+adjPathCos j|) ∧
    spectrum (laplacian G) = multisetValues y ∧
    (∀ p, (finalPair p → y p = 0) ∧ (¬ finalPair p → 0 < y p)) ∧
    lapEnergy G = 2*(∑ i : Fin m, ∑ j : Fin n, |pathCos i+pathCos j-1/(m:ℝ)-1/(n:ℝ)|)

end Audit.A3374s25
