import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3636s36

open Matrix
open scoped BigOperators Classical
abbrev SignedMatrix (V : Type) := Matrix V V ℝ

def signedEntry (x : ℝ) : Prop := x = 0 ∨ x = 1 ∨ x = -1
def signedAdj {V : Type} (A : SignedMatrix V) : Prop :=
  (∀ i, A i i = 0) ∧ (∀ i j, A i j = A j i) ∧ ∀ i j, signedEntry (A i j)
def incidence {V E : Type} [Fintype V] [Fintype E]
    (A : SignedMatrix V) (H : Matrix V E ℝ) : Prop :=
  signedAdj A ∧ (∀ i e, signedEntry (H i e)) ∧ (∀ e, ∑ i, |H i e| = 2) ∧
    ∀ i j, i ≠ j →
      (∑ e, |H i e| * |H j e|) = |A i j| ∧
      ∀ e, H i e ≠ 0 → H j e ≠ 0 → H i e * H j e = -A i j

noncomputable def signedLine {V E : Type} [Fintype V] [DecidableEq E]
    (H : Matrix V E ℝ) : SignedMatrix E :=
  Matrix.of fun e f => if e = f then 0 else -(∑ i, H i e * H i f)
noncomputable def degree {V : Type} [Fintype V] (A : SignedMatrix V) (v : V) : ℝ :=
  ∑ w, |A v w|

noncomputable def complete (n : ℕ) : SignedMatrix (Fin n) :=
  Matrix.of fun i j => if i = j then 0 else 1
noncomputable def spectrum {V : Type} [Fintype V] [DecidableEq V]
    (A : SignedMatrix V) : Multiset ℝ := A.charpoly.roots
noncomputable def laplacian {V : Type} [Fintype V] [DecidableEq V]
    (A : SignedMatrix V) : SignedMatrix V := Matrix.diagonal (degree A) - A
noncomputable def energy {V : Type} [Fintype V] [DecidableEq V]
    (A : SignedMatrix V) : ℝ := ((spectrum A).map fun t => |t|).sum
noncomputable def lapEnergy {V : Type} [Fintype V] [DecidableEq V]
    (A : SignedMatrix V) : ℝ :=
  ((spectrum (laplacian A)).map fun t =>
    |t - (∑ w, degree A w) / (Fintype.card V : ℝ)|).sum


noncomputable def unsignedLine {V E : Type} [Fintype V] [DecidableEq E] (H : Matrix V E ℝ) : SignedMatrix E :=
  Matrix.of fun e f => if e=f then 0 else ∑ i, |H i e| * |H i f|

noncomputable def absoluteIncidence {V E : Type} (H : Matrix V E ℝ) : Matrix V E ℝ :=
  H.map (fun x => |x|)


def simpleClosed {V : Type} (A : SignedMatrix V) (n : ℕ) (v : ℕ → V) : Prop :=
  3 ≤ n ∧ v n=v 0 ∧ Set.InjOn v (Set.Iio n) ∧ ∀ i < n, A (v i) (v (i+1)) ≠ 0

def component {V : Type} (A : SignedMatrix V) (S : Set V) : Prop :=
  ∃ u : V, S={v | Relation.ReflTransGen (fun x y => A x y ≠ 0) u v}

noncomputable def compCount {V : Type} (A : SignedMatrix V) := Nat.card {S : Set V // component A S}
def bipartite {V : Type} (A : SignedMatrix V) : Prop :=
  ∀ n v, simpleClosed A n v → Even n

noncomputable def bipartiteCount {V : Type} (A : SignedMatrix V) :=
  Nat.card {S : Set V // component A S ∧ bipartite (A.submatrix (Subtype.val : S → V) Subtype.val)}

def regular {V : Type} [Fintype V] (A : SignedMatrix V) (k : ℝ) : Prop :=
  ∀ v, degree A v = k

noncomputable def firstIndices {n : ℕ} (b : ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun i => i.val < n-b)
noncomputable def middleIndices {n : ℕ} (a b : ℕ) : Finset (Fin n) :=
  (firstIndices b).filter (fun i => a ≤ i.val)

def eigenvalues {V : Type} [Fintype V] [DecidableEq V] (A : SignedMatrix V) (k : ℝ)
    (a b : ℕ) (f : Fin (Fintype.card V) → ℝ) : Prop :=
  spectrum A = Finset.univ.val.map f ∧
    ∀ i, (i.val < a → f i = -k) ∧
      (a ≤ i.val → i.val < Fintype.card V-b → -k < f i ∧ f i < k) ∧
      (Fintype.card V-b ≤ i.val → f i = k)

set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  ∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (A : SignedMatrix V) (H : Matrix V E ℝ) (k : ℕ), 0 < k →
    signedAdj A → (∀ i j, 0 ≤ A i j) → incidence (-A) H → regular A k →
    let a := bipartiteCount A
    let b := compCount A
    ∀ f, eigenvalues A k a b f →
      let n := Fintype.card V
      let d := Fintype.card E+a-n
      let U := unsignedLine H
      let G := -U
      let K : ℝ := k
      let y := fun i => 2-K-f i
      let z := fun i => 3*K-4+f i
      let w := fun i : Fin n => if i.val+1+b=n then 2*K-2+f i else K-2+f i
      let u := fun i => K-f i
      let en := (∑ i ∈ firstIndices a, |f i+K-2|) + 2*d
      n ≤ Fintype.card E+a ∧ signedLine (absoluteIncidence H) = G ∧
      spectrum G = Multiset.replicate b (-(2*K-2)) + (middleIndices a b).val.map y + Multiset.replicate d 2 ∧
      spectrum (laplacian G) = Multiset.replicate b (4*K-4) + (middleIndices b a).val.map z +
        Multiset.replicate d (2*K-4) ∧ laplacian G = Matrix.diagonal (degree U) + U ∧
      (∀ i ∈ middleIndices a b, -(2*K-2) < y i ∧ y i < 2 ∧ -2 < w i ∧ w i < 2*K-2) ∧
      (∀ i ∈ middleIndices b a, 2*K-4 < z i ∧ z i < 4*K-4 ∧ 0 < u i ∧ u i < 2*K) ∧
      energy G = en ∧ lapEnergy G = en ∧
      spectrum U = (spectrum G).map Neg.neg ∧
      spectrum U = Multiset.replicate b (2*K-2) + (middleIndices a b).val.map w + Multiset.replicate d (-2) ∧
      spectrum (laplacian U) = Multiset.replicate b 0 + (middleIndices b a).val.map u + Multiset.replicate d (2*K) ∧
      energy U = energy G ∧ lapEnergy U = energy G ∧ lapEnergy G = energy G

end Audit.A3636s36
