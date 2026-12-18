import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3222s65

open Matrix
open scoped BigOperators Classical

def signedGraph {V : Type} (A : Matrix V V ℝ) : Prop :=
  (∀ i, A i i = 0) ∧ (∀ i j, A i j = A j i) ∧
    ∀ i j, A i j = 0 ∨ A i j = 1 ∨ A i j = -1
noncomputable def degree {V : Type} [Fintype V] (A : Matrix V V ℝ) (u : V) : ℝ :=
  ∑ v, |A u v|
noncomputable def product {I : Type} [Fintype I] [DecidableEq I] {X : I → Type}
    [∀ i, DecidableEq (X i)] (P : ∀ i, Matrix (X i) (X i) ℝ) : Matrix (∀ i,X i) (∀ i,X i) ℝ :=
  Matrix.of fun u v => ∑ i, if ∀ j, j ≠ i → u j = v j then P i (u i) (v i) else 0
noncomputable def edges {V : Type} [Fintype V] (A : Matrix V V ℝ) : ℝ :=
  (∑ u, degree A u)/2

set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  ∀ (I : Type) [Fintype I] [Nonempty I] [DecidableEq I] (X : I → Type)
    [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)] [∀ i, DecidableEq (X i)]
    (P : ∀ i, Matrix (X i) (X i) ℝ) (kᵢ : I → ℕ),
    (∀ i, signedGraph (P i) ∧ ∀ j, degree (P i) j = kᵢ i) →
    let k : ℝ := ∑ i, (kᵢ i : ℝ)
    let n : ℝ := Fintype.card (∀ i, X i)
    let m := edges (product P)
    m-n = (k-2)*n ∧ m = (1/2:ℝ)*2*(k-1)*n

end Audit.A3222s65
