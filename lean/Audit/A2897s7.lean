import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2897s7

open scoped Classical

noncomputable def colorSet {V : Type*} (n : ℕ) (G : ℕ → SimpleGraph V)
    (e : Sym2 V) : Finset ℕ :=
  (Finset.Icc 1 (n / 2)).filter (fun i => e ∈ (G i).edgeSet)

noncomputable def matchingSet {V : Type*} [DecidableEq V] (M : Finset (Sym2 V)) : Prop :=
  ∀ e ∈ M, ¬ e.IsDiag ∧ ∀ f ∈ M, e ≠ f → Disjoint e.toFinset f.toFinset

noncomputable def ptPair {V : Type*} [DecidableEq V] (n : ℕ)
    (G : ℕ → SimpleGraph V) (M : Finset (Sym2 V)) (φ : Sym2 V → ℕ) : Prop :=
  (∀ e ∈ M, φ e ∈ Finset.Icc 1 (n / 2)) ∧
  (∀ e ∈ M, e ∈ (G (φ e)).edgeSet) ∧
  Set.InjOn φ (M : Set (Sym2 V))

noncomputable def tvPair {V : Type*} [DecidableEq V] (n : ℕ)
    (G : ℕ → SimpleGraph V) (M : Finset (Sym2 V)) (φ : Sym2 V → ℕ) : Prop :=
  ptPair n G M φ ∧ ∀ i ∈ Finset.Icc 1 (n / 2), ∃ e ∈ M, φ e = i

noncomputable def vertexSet {V : Type*} [Fintype V] [DecidableEq V]
    (M : Finset (Sym2 V)) : Finset V :=
  (Finset.univ : Finset V).filter (fun v => ∃ e ∈ M, v ∈ e)

noncomputable def digraphArc {V : Type*} [DecidableEq V] (n : ℕ) (G : ℕ → SimpleGraph V)
    (M : Finset (Sym2 V)) (φ : Sym2 V → ℕ) (x y : V) : Prop :=
  ∃ z : V, y ≠ z ∧ (s(x, z) ∈ M) ∧ φ (s(x, z)) ∈ colorSet n G (s(x, y))

noncomputable def inNeighbourSet {V : Type*} [Fintype V] [DecidableEq V] (n : ℕ)
    (G : ℕ → SimpleGraph V) (M : Finset (Sym2 V)) (φ : Sym2 V → ℕ) (x : V) : Finset V :=
  (Finset.univ : Finset V).filter (fun u => digraphArc n G M φ u x)

noncomputable def claim_1 : Prop :=
  ∀ (n : ℕ) (V : Type*) [Fintype V] [DecidableEq V] (G : ℕ → SimpleGraph V)
    [∀ i, DecidableRel (G i).Adj]
    (hne : 2 ≤ n) (heven : Even n) (hcard : Fintype.card V = n)
    (hdeg : ∀ i ∈ Finset.Icc 1 (n / 2), ∀ v : V, n / 2 ≤ (G i).degree v)
    (hno : ¬ ∃ (M : Finset (Sym2 V)) (φ : Sym2 V → ℕ),
      matchingSet M ∧ tvPair n G M φ)
    (M : Finset (Sym2 V)) (φ : Sym2 V → ℕ)
    (hM : matchingSet M) (hφ : ptPair n G M φ)
    (hmax : ∀ (N : Finset (Sym2 V)) (ψ : Sym2 V → ℕ),
      matchingSet N → ptPair n G N ψ → N.card ≤ M.card)
    (hsize : M.card = n / 2 - 1)
    (hmiss : ¬ ∃ e ∈ M, φ e = 1)
    (z z' x y : V)
    (hzz' : z ≠ z' ∧ ((Finset.univ : Finset V) \ vertexSet M = {z, z'}))
    (hxy : s(x, y) ∈ M)
    (hdin : (inNeighbourSet n G M φ x).card ≥ n / 2 - 1 - 1)
    (hcol : 1 ∈ colorSet n G (s(y, z)))
    (hφxy : φ (s(x, y)) = 2)
    (M' : Finset (Sym2 V)) (φ' : Sym2 V → ℕ)
    (hM' : M' = (M.erase (s(x, y))) ∪ {s(y, z)})
    (hφ' : (∀ e ∈ M', e ≠ s(y, z) → φ' e = φ e) ∧ φ' (s(y, z)) = 1),
    ((inNeighbourSet n G M' φ' x).filter (fun v => v ∉ ({x, z, z'} : Finset V))).card
      ≥ n / 2 - 1 - 1 ∧
    (((G 2).neighborFinset z').filter (fun v => v ∉ ({x, y, z'} : Finset V))).card ≥ n / 2

end Audit.A2897s7
