import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3560s16

def EdgeRel {n m : ℕ} (src tgt : Fin m → Fin n) (S : Finset (Fin m)) (a b : Fin n) : Prop :=
  ∃ e ∈ S, (src e = a ∧ tgt e = b) ∨ (src e = b ∧ tgt e = a)

def EdgesConnected {n m : ℕ} (src tgt : Fin m → Fin n) (S : Finset (Fin m)) : Prop :=
  ∀ u v : Fin n, Relation.ReflTransGen (EdgeRel src tgt S) u v

def IsSpanningTreeEdges {n m : ℕ} (src tgt : Fin m → Fin n) (S : Finset (Fin m)) : Prop :=
  EdgesConnected src tgt S ∧ S.card + 1 = n

noncomputable def spanningTreeCount {n m : ℕ} (src tgt : Fin m → Fin n) : ℕ :=
  letI : DecidablePred (fun S : Finset (Fin m) => IsSpanningTreeEdges src tgt S) := Classical.decPred _
  (Finset.univ.filter (fun S : Finset (Fin m) => IsSpanningTreeEdges src tgt S)).card

def degreeCount {n m : ℕ} (src tgt : Fin m → Fin n) (i : Fin n) : ℤ :=
  ∑ e : Fin m, (if src e = i ∨ tgt e = i then 1 else 0)

def connectingCount {n m : ℕ} (src tgt : Fin m → Fin n) (i j : Fin n) : ℤ :=
  ∑ e : Fin m, (if (src e = i ∧ tgt e = j) ∨ (src e = j ∧ tgt e = i) then 1 else 0)

def laplacianMatrix {n m : ℕ} (src tgt : Fin m → Fin n) : Matrix (Fin n) (Fin n) ℤ :=
  fun i j => if i = j then degreeCount src tgt i else -connectingCount src tgt i j

def reducedLaplacianMatrix {n m : ℕ} (src tgt : Fin m → Fin n) (i : Fin n) :
    Matrix {j : Fin n // j ≠ i} {j : Fin n // j ≠ i} ℤ :=
  fun a b => laplacianMatrix src tgt a.1 b.1

def reducedLaplacianDetAbs {n m : ℕ} (src tgt : Fin m → Fin n) (i : Fin n) : ℕ :=
  Int.natAbs (reducedLaplacianMatrix src tgt i).det

def claim_1 : Prop :=
  ∀ (n m : ℕ) (src tgt : Fin m → Fin n),
    (∀ e : Fin m, src e ≠ tgt e) →
    EdgesConnected src tgt Finset.univ →
    ∀ i : Fin n,
      spanningTreeCount src tgt = reducedLaplacianDetAbs src tgt i

end Audit.A3560s16
