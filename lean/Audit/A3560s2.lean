import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3560s2

structure PaperGraph (V : Type*) where
  adjacency : V → V → ℕ
  symm : ∀ v w, adjacency v w = adjacency w v
  loopless : ∀ v, adjacency v v = 0

noncomputable def PaperMaxSet {V : Type*} [Fintype V] (f : V → ℤ) : Finset V :=
  Finset.univ.filter (fun v => ∀ w, f w ≤ f v)

noncomputable def PaperMinSet {V : Type*} [Fintype V] (f : V → ℤ) : Finset V :=
  Finset.univ.filter (fun v => ∀ w, f v ≤ f w)

def PaperOutdeg {V : Type*} [Fintype V] [DecidableEq V]
    (G : PaperGraph V) (A : Finset V) (v : V) : ℕ :=
  ∑ w ∈ Finset.univ.filter (fun w => w ∉ A), G.adjacency v w

def PaperLaplacianAt {V : Type*} [Fintype V] [DecidableEq V]
    (G : PaperGraph V) (f : V → ℤ) (v : V) : ℤ :=
  ∑ w, (G.adjacency v w : ℤ) * (f v - f w)

def claim_1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : PaperGraph V),
    Nonempty V →
    (∀ v w : V, Relation.ReflTransGen (fun x y => G.adjacency x y ≠ 0) v w) →
    ∀ f : V → ℤ,
      (∀ v ∈ PaperMaxSet f,
        (PaperOutdeg G (PaperMaxSet f) v : ℤ) ≤ PaperLaplacianAt G f v) ∧
      (∀ v ∈ PaperMinSet f,
        PaperLaplacianAt G f v ≤ -(PaperOutdeg G (PaperMinSet f) v : ℤ))

end Audit.A3560s2
