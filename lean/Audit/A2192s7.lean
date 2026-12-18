import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2192s7

open scoped BigOperators
open Classical

def bethe {n : ℕ} (T : SimpleGraph (Fin n)) (o : Fin n) (d k : ℕ) : Prop :=
  2≤k ∧ 1≤d ∧ T.IsTree ∧
  (∀ v, T.dist o v<k) ∧ (∃ v, T.dist o v=k-1) ∧ T.degree o=d ∧
  (∀ v, 0<T.dist o v → T.dist o v<k-1 → T.degree v=d+1) ∧
  (∀ v, T.dist o v=k-1 → T.degree v=1)

noncomputable def adjacencyDegree {n : ℕ} (T : SimpleGraph (Fin n)) (α : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  α • Matrix.diagonal (fun v => (T.degree v : ℝ)) + (1-α) • T.adjMatrix ℝ

noncomputable def leading (α : ℝ) (d k j : ℕ) : Matrix (Fin j) (Fin j) ℝ :=
  Matrix.of fun u v =>
    if u.val=v.val then
      if u.val=0 then α
      else if u.val+1=k then α*d
      else α*((d:ℝ)+1)
    else if u.val+1=v.val ∨ v.val+1=u.val then (1-α)*Real.sqrt d
    else 0

noncomputable def multiplicity {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (x : ℝ) : ℕ :=
  Polynomial.rootMultiplicity x A.charpoly

noncomputable def largest {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  sSup {x | A.charpoly.IsRoot x}

set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  ∀ (n d k : ℕ) (T : SimpleGraph (Fin n)) (o : Fin n) (α : ℝ),
    0≤α ∧ α<1 → bethe T o d k →
    (largest (leading α d k k) = largest (adjacencyDegree T α)) ∧
    (∀ x : ℝ, multiplicity (adjacencyDegree T α) x =
      ∑ j ∈ Finset.range k, multiplicity (leading α d k (j+1)) x) ∧
    (∀ x : ℝ, multiplicity (adjacencyDegree T α) x =
      multiplicity (leading α d k k) x +
      ∑ j ∈ Finset.range (k-1), (d^(k-2-j)*(d-1))*multiplicity (leading α d k (j+1)) x)

end Audit.A2192s7
