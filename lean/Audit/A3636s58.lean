import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3636s58

open Matrix
open scoped BigOperators Classical

def signedGraph {V : Type} (A : Matrix V V ℝ) : Prop :=
  (∀ i, A i i=0) ∧ (∀ i j, A i j=A j i) ∧ ∀ i j, A i j=0 ∨ A i j=1 ∨ A i j= -1

noncomputable def degree {V : Type} [Fintype V] (A : Matrix V V ℝ) (v : V) :=
  ∑ u, |A v u|
noncomputable def laplacian {V : Type} [Fintype V] [DecidableEq V] (A : Matrix V V ℝ) :=
  Matrix.diagonal (degree A)-A

def difference {I : Type} {V : I → Type} [∀ i, DecidableEq (V i)]
    (u v : ∀ i,V i) (i : I) : Bool := decide (u i ≠ v i)

def unitMask {I : Type} [DecidableEq I] (i j : I) : Bool := decide (j=i)

noncomputable def product {I : Type} [Fintype I] [DecidableEq I] {V : I → Type}
    [∀ i, DecidableEq (V i)] (A : ∀ i, Matrix (V i) (V i) ℝ) :
    Matrix (∀ i,V i) (∀ i,V i) ℝ :=
  Matrix.of fun u v =>
    if difference u v ∈ Finset.univ.image unitMask then
      ∏ i, if difference u v i then A i (u i) (v i) else 1
    else 0

noncomputable def embedded {I : Type} [Fintype I] [DecidableEq I] {V : I → Type}
    [∀ i, DecidableEq (V i)] (A : ∀ i, Matrix (V i) (V i) ℝ) (j : I) :
    Matrix (∀ i,V i) (∀ i,V i) ℝ :=
  Matrix.of fun u v => ∏ i, (if unitMask j i then A i else 1) (u i) (v i)

def diagonalises {V : Type} [Fintype V] [DecidableEq V] (A : Matrix V V ℝ) (f : V → ℝ) : Prop :=
  ∃ U W : Matrix V V ℝ, U*W=1 ∧ W*U=1 ∧ U*A*W=Matrix.diagonal f

set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I] [Nonempty I] (V : I → Type)
    [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)] [∀ i, DecidableEq (V i)]
    (A : ∀ i, Matrix (V i) (V i) ℝ), (∀ i, signedGraph (A i)) →
      let L := laplacian (product A)
      L = ∑ i, embedded (fun j => laplacian (A j)) i ∧
      ∀ f : ∀ i,V i → ℝ, (∀ i, diagonalises (laplacian (A i)) (f i)) →
        diagonalises L (fun u => ∑ i, f i (u i)) ∧
        ∀ (first : I) (index : ∀ i,V i → ℕ),
          (∀ i, Function.Injective (index i)) → (∀ i x, index i x < Fintype.card (V i)) →
          ∃ μ : (∀ i,V i) → ℝ, diagonalises L μ ∧
            ∀ (j : ℕ) (w : ∀ i,V i), index first (w first)=j →
              ∀ v : ∀ i,V i, (∀ i, index i (v i)=j) → μ w = ∑ i, f i (v i)

end Audit.A3636s58
