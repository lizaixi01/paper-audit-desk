import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3636s1

structure SignedGraph where
  V : Type
  fintypeV : Fintype V
  adj : V → V → Prop
  adjDec : ∀ u v : V, Decidable (adj u v)
  symm : ∀ {u v : V}, adj u v → adj v u
  loopless : ∀ u : V, ¬ adj u u
  sigma : V → V → ℤ
  sigma_symm : ∀ {u v : V}, adj u v → sigma u v = sigma v u
  sigma_edge : ∀ {u v : V}, adj u v → sigma u v = 1 ∨ sigma u v = -1

def SignedGraph.adjMatrix (Sg : SignedGraph) : Matrix Sg.V Sg.V ℤ :=
  fun u v => @ite ℤ (Sg.adj u v) (Sg.adjDec u v) (Sg.sigma u v) 0

def SignedGraph.underlyingAdjMatrix (Sg : SignedGraph) : Matrix Sg.V Sg.V ℤ :=
  fun u v => @ite ℤ (Sg.adj u v) (Sg.adjDec u v) 1 0

def cyclicSucc (l : ℕ) (h : 0 < l) (i : Fin l) : Fin l :=
  ⟨(i.val + 1) % l, Nat.mod_lt (i.val + 1) h⟩

def SignedGraph.IsCycle (Sg : SignedGraph) (l : ℕ) (h : 3 ≤ l) (c : Fin l → Sg.V) : Prop :=
  Function.Injective c ∧
    ∀ i : Fin l,
      Sg.adj (c i)
        (c (cyclicSucc l (Nat.lt_of_lt_of_le (Nat.succ_pos 2) h) i))

def SignedGraph.cycleSign (Sg : SignedGraph) (l : ℕ) (h : 0 < l) (c : Fin l → Sg.V) : ℤ :=
  Finset.univ.prod (fun i : Fin l => Sg.sigma (c i) (c (cyclicSucc l h i)))

def SignedGraph.Balanced (Sg : SignedGraph) : Prop :=
  ∀ (l : ℕ) (h : 3 ≤ l) (c : Fin l → Sg.V),
    Sg.IsCycle l h c →
      0 < Sg.cycleSign l (Nat.lt_of_lt_of_le (Nat.succ_pos 2) h) c

def IsSignDiagonal {V : Type} (S : Matrix V V ℤ) : Prop :=
  (∀ u v : V, u ≠ v → S u v = 0) ∧
  (∀ u : V, S u u = 1 ∨ S u u = -1)

def MatrixNonnegative {V : Type} (M : Matrix V V ℤ) : Prop :=
  ∀ u v : V, 0 ≤ M u v

noncomputable def claim_1 : Prop :=
  ∀ Sg : SignedGraph,
    letI := Sg.fintypeV
    let A := SignedGraph.adjMatrix Sg
    let G := SignedGraph.underlyingAdjMatrix Sg
    (SignedGraph.Balanced Sg ↔
      ∃ S : Matrix Sg.V Sg.V ℤ,
        IsSignDiagonal S ∧ MatrixNonnegative (S * A * S)) ∧
    (∀ S : Matrix Sg.V Sg.V ℤ,
      IsSignDiagonal S →
      MatrixNonnegative (S * A * S) →
      S * A * S = G)

end Audit.A3636s1
