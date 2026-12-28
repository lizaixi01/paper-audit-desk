import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3111s21

open scoped Classical

def subAdj {V : Type*} (S : Finset (Sym2 V)) (u v : V) : Prop :=
  s(u, v) ∈ S

def subReach {V : Type*} (S : Finset (Sym2 V)) (u v : V) : Prop :=
  Relation.ReflTransGen (subAdj S) u v

noncomputable def componentVertices {V : Type*} [Fintype V]
    (S : Finset (Sym2 V)) (v : V) : Finset V :=
  Finset.univ.filter (fun w => subReach S v w)

noncomputable def subDegree {V : Type*} [Fintype V]
    (S : Finset (Sym2 V)) (v : V) : ℕ :=
  (Finset.univ.filter (fun w => s(v, w) ∈ S)).card

def componentBipartite {V : Type*} [Fintype V]
    (S : Finset (Sym2 V)) (v : V) : Prop :=
  ∃ color : V → Bool,
    ∀ u, u ∈ componentVertices S v → ∀ w, w ∈ componentVertices S v →
      s(u, w) ∈ S → color u ≠ color w

def componentOddUnicyclic {V : Type*} [Fintype V]
    (S : Finset (Sym2 V)) (v : V) : Prop :=
  (componentVertices S v).sum (fun w => subDegree S w) =
      2 * (componentVertices S v).card ∧
    ¬ componentBipartite S v

def allComponentsOddUnicyclic {V : Type*} [Fintype V]
    (S : Finset (Sym2 V)) : Prop :=
  ∀ v : V, componentOddUnicyclic S v

noncomputable def componentCount {V : Type*} [Fintype V]
    (S : Finset (Sym2 V)) : ℕ :=
  (Finset.univ.image (fun v : V => componentVertices S v)).card

noncomputable def degreeZ {V : Type*} [Fintype V]
    (G : SimpleGraph V) (v : V) : ℤ :=
  ((Finset.univ.filter (fun w => G.Adj v w)).card : ℤ)

noncomputable def signlessLaplacian {V : Type*} [Fintype V]
    (G : SimpleGraph V) : Matrix V V ℤ :=
  fun v w =>
    if v = w then degreeZ G v
    else if G.Adj v w then 1 else 0

def claim_1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    Matrix.det (signlessLaplacian G) =
      (G.edgeFinset.powerset).sum (fun S =>
        if allComponentsOddUnicyclic S
        then (4 : ℤ) ^ componentCount S
        else 0)

end Audit.A3111s21
