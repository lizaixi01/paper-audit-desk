import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3636s2

structure SignedGraphData (V E : Type) where
  tail : E → V
  head : E → V
  loopless : ∀ e : E, tail e ≠ head e
  simple : ∀ e f : E,
    ((tail e = tail f ∧ head e = head f) ∨
      (tail e = head f ∧ head e = tail f)) → e = f
  sign : E → ℝ
  sign_is_unit : ∀ e : E, sign e = 1 ∨ sign e = -1

def sgAdj {V E : Type} (S : SignedGraphData V E) (u v : V) : Prop :=
  ∃ e : E, (S.tail e = u ∧ S.head e = v) ∨ (S.tail e = v ∧ S.head e = u)

def sgReach {V E : Type} (S : SignedGraphData V E) (u v : V) : Prop :=
  Relation.ReflTransGen (sgAdj S) u v

def sgIsComponent {V E : Type} (S : SignedGraphData V E) (C : Set V) : Prop :=
  (∃ u : V, u ∈ C) ∧
    (∀ u : V, u ∈ C → ∀ v : V, sgReach S u v ↔ v ∈ C)

def sgIsBalancedComponent {V E : Type} (S : SignedGraphData V E) (C : Set V) : Prop :=
  ∃ s : V → ℝ,
    (∀ u : V, s u = 1 ∨ s u = -1) ∧
      (∀ e : E, S.tail e ∈ C → s (S.tail e) * s (S.head e) = S.sign e)

def sgIsBipartiteComponent {V E : Type} (S : SignedGraphData V E) (C : Set V) : Prop :=
  ∃ col : V → Bool, ∀ e : E, S.tail e ∈ C → col (S.tail e) ≠ col (S.head e)

noncomputable def sgComponentCount {V E : Type} (S : SignedGraphData V E) : ℕ :=
  Nat.card ({C : Set V // sgIsComponent S C})

noncomputable def sgBalancedComponentCount {V E : Type} (S : SignedGraphData V E) : ℕ :=
  Nat.card ({C : Set V // sgIsComponent S C ∧ sgIsBalancedComponent S C})

noncomputable def sgBipartiteComponentCount {V E : Type} (S : SignedGraphData V E) : ℕ :=
  Nat.card ({C : Set V // sgIsComponent S C ∧ sgIsBipartiteComponent S C})

noncomputable def sgDegree {V E : Type} [Fintype E]
    (S : SignedGraphData V E) (v : V) : ℝ :=
  letI : DecidableEq V := Classical.decEq V
  ((Finset.univ.filter (fun e : E => S.tail e = v ∨ S.head e = v)).card : ℝ)

noncomputable def sgSignedAdjMatrix {V E : Type} [Fintype E]
    (S : SignedGraphData V E) : Matrix V V ℝ :=
  letI : DecidableEq V := Classical.decEq V
  fun u v =>
    (Finset.univ : Finset E).sum (fun e : E =>
      if (S.tail e = u ∧ S.head e = v) ∨ (S.tail e = v ∧ S.head e = u)
      then S.sign e else 0)

noncomputable def sgUnsignedAdjMatrix {V E : Type} [Fintype E]
    (S : SignedGraphData V E) : Matrix V V ℝ :=
  letI : DecidableEq V := Classical.decEq V
  fun u v =>
    (Finset.univ : Finset E).sum (fun e : E =>
      if (S.tail e = u ∧ S.head e = v) ∨ (S.tail e = v ∧ S.head e = u)
      then (1 : ℝ) else 0)

noncomputable def sgIncidence {V E : Type}
    (S : SignedGraphData V E) : Matrix V E ℝ :=
  letI : DecidableEq V := Classical.decEq V
  fun v e =>
    if v = S.tail e then 1
    else if v = S.head e then -S.sign e
    else 0

noncomputable def sgSignedLaplacian {V E : Type} [Fintype E]
    (S : SignedGraphData V E) : Matrix V V ℝ :=
  letI : DecidableEq V := Classical.decEq V
  Matrix.diagonal (fun v : V => sgDegree S v) - sgSignedAdjMatrix S

noncomputable def sgUnsignedLaplacian {V E : Type} [Fintype E]
    (S : SignedGraphData V E) : Matrix V V ℝ :=
  letI : DecidableEq V := Classical.decEq V
  Matrix.diagonal (fun v : V => sgDegree S v) - sgUnsignedAdjMatrix S

noncomputable def sgSignlessLaplacian {V E : Type} [Fintype E]
    (S : SignedGraphData V E) : Matrix V V ℝ :=
  letI : DecidableEq V := Classical.decEq V
  Matrix.diagonal (fun v : V => sgDegree S v) + sgUnsignedAdjMatrix S

noncomputable def sgMatrixRank {V W : Type} [Fintype V]
    (M : Matrix V W ℝ) : ℕ :=
  Module.finrank ℝ (Submodule.span ℝ (Set.range (fun w : W => fun v : V => M v w)))

noncomputable def claim_1 : Prop :=
  ∀ {V E : Type} [Fintype V] [Fintype E],
    ∀ S : SignedGraphData V E,
      sgMatrixRank (sgIncidence S) = Fintype.card V - sgBalancedComponentCount S ∧
      sgMatrixRank (sgSignedLaplacian S) = Fintype.card V - sgBalancedComponentCount S ∧
      sgMatrixRank (sgUnsignedLaplacian S) = Fintype.card V - sgComponentCount S ∧
      sgMatrixRank (sgSignlessLaplacian S) = Fintype.card V - sgBipartiteComponentCount S

end Audit.A3636s2
