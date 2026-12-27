import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3636s14

structure SignedGraphData where
  vertexCount : ℕ
  adj : Fin vertexCount → Fin vertexCount → Prop
  sign : Fin vertexCount → Fin vertexCount → ℤ

def IsValidSignedGraph (S : SignedGraphData) : Prop :=
  (∀ u v : Fin S.vertexCount, S.adj u v → S.adj v u) ∧
  (∀ u : Fin S.vertexCount, ¬ S.adj u u) ∧
  (∀ u v : Fin S.vertexCount, S.adj u v → S.sign u v = 1 ∨ S.sign u v = -1) ∧
  (∀ u v : Fin S.vertexCount, S.adj u v → S.sign u v = S.sign v u)

inductive GraphReach {V : Type} (adj : V → V → Prop) : V → V → Prop
  | refl (v : V) : GraphReach adj v v
  | step {u v w : V} : adj u v → GraphReach adj v w → GraphReach adj u w

inductive ClosedWalkSign {V : Type} (adj : V → V → Prop) (sign : V → V → ℤ) :
    V → V → ℤ → Prop
  | nil (v : V) : ClosedWalkSign adj sign v v 1
  | cons {u v w : V} {s : ℤ} :
      adj u v → ClosedWalkSign adj sign v w s →
        ClosedWalkSign adj sign u w (sign u v * s)

def BalancedOnComponent {V : Type} (adj : V → V → Prop) (sign : V → V → ℤ)
    (C : Finset V) : Prop :=
  ∀ v : V, v ∈ C → ∀ s : ℤ, ClosedWalkSign adj sign v v s → s = 1

noncomputable def componentVertexSet {V : Type} [Fintype V]
    (adj : V → V → Prop) (v : V) : Finset V :=
  letI : DecidableEq V := Classical.decEq V
  letI := Classical.propDecidable
  Finset.univ.filter (fun w : V => GraphReach adj v w)

noncomputable def componentCollection {V : Type} [Fintype V]
    (adj : V → V → Prop) : Finset (Finset V) :=
  letI : DecidableEq V := Classical.decEq V
  letI : DecidableEq (Finset V) := Classical.decEq (Finset V)
  letI := Classical.propDecidable
  Finset.univ.image (fun v : V => componentVertexSet adj v)

noncomputable def balancedComponentCount {V : Type} [Fintype V]
    (adj : V → V → Prop) (sign : V → V → ℤ) : ℕ :=
  letI : DecidableEq V := Classical.decEq V
  letI : DecidableEq (Finset V) := Classical.decEq (Finset V)
  letI := Classical.propDecidable
  Finset.card
    ((componentCollection adj).filter
      (fun C : Finset V => BalancedOnComponent adj sign C))

noncomputable def bSignedGraph (S : SignedGraphData) : ℕ :=
  balancedComponentCount (V := Fin S.vertexCount) S.adj S.sign

def cartAdj {ν : ℕ} (S : Fin ν → SignedGraphData)
    (x y : (i : Fin ν) → Fin ((S i).vertexCount)) : Prop :=
  ∃ i : Fin ν,
    (S i).adj (x i) (y i) ∧
      ∀ j : Fin ν, j ≠ i → x j = y j

noncomputable def cartSign {ν : ℕ} (S : Fin ν → SignedGraphData)
    (x y : (i : Fin ν) → Fin ((S i).vertexCount)) : ℤ :=
  letI := Classical.propDecidable
  Finset.prod Finset.univ (fun i : Fin ν =>
    if (S i).adj (x i) (y i) ∧
        (∀ j : Fin ν, j ≠ i → x j = y j) then
      (S i).sign (x i) (y i)
    else
      1)

noncomputable def claim_1 : Prop :=
  ∀ (ν : ℕ) (S : Fin ν → SignedGraphData),
    (∀ i : Fin ν, IsValidSignedGraph (S i)) →
      balancedComponentCount
          (V := (i : Fin ν) → Fin ((S i).vertexCount))
          (cartAdj S) (cartSign S)
        = Finset.prod Finset.univ (fun i : Fin ν => bSignedGraph (S i))

end Audit.A3636s14
