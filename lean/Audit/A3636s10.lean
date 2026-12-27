import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3636s10

open scoped BigOperators

def bitVal (b : Fin 2) : ℕ := b.val

noncomputable def nepsBetaEntry {ν : ℕ} {n : Fin ν → ℕ}
    (A : (i : Fin ν) → Matrix (Fin (n i)) (Fin (n i)) ℝ)
    (β : Fin ν → Fin 2)
    (u v : (i : Fin ν) → Fin (n i)) : ℝ :=
  if (∀ i : Fin ν, (β i = 0 ∧ u i = v i) ∨ (β i = 1 ∧ u i ≠ v i)) then
    (∏ i : Fin ν, (if β i = 0 then (1 : ℝ) else A i (u i) (v i)))
  else 0

noncomputable def nepsMatrix {ν : ℕ} {n : Fin ν → ℕ}
    (A : (i : Fin ν) → Matrix (Fin (n i)) (Fin (n i)) ℝ)
    (B : Finset (Fin ν → Fin 2)) :
    Matrix ((i : Fin ν) → Fin (n i)) ((i : Fin ν) → Fin (n i)) ℝ :=
  fun u v => ∑ β ∈ B, nepsBetaEntry A β u v

noncomputable def tensorFamily {ν : ℕ} {n : Fin ν → ℕ}
    (M : (i : Fin ν) → Matrix (Fin (n i)) (Fin (n i)) ℝ) :
    Matrix ((i : Fin ν) → Fin (n i)) ((i : Fin ν) → Fin (n i)) ℝ :=
  fun u v => ∏ i : Fin ν, M i (u i) (v i)

noncomputable def nepsFormulaMatrix {ν : ℕ} {n : Fin ν → ℕ}
    (A : (i : Fin ν) → Matrix (Fin (n i)) (Fin (n i)) ℝ)
    (B : Finset (Fin ν → Fin 2)) :
    Matrix ((i : Fin ν) → Fin (n i)) ((i : Fin ν) → Fin (n i)) ℝ :=
  fun u v =>
    ∑ β ∈ B,
      (tensorFamily (n := n) (fun i : Fin ν => (A i) ^ (bitVal (β i)))) u v

noncomputable def IsSimpleSignedAdj {V : Type} [Fintype V] [DecidableEq V]
    (M : Matrix V V ℝ) : Prop :=
  (∀ v : V, M v v = 0) ∧
  (∀ u v : V, M u v = M v u) ∧
  (∀ u v : V, M u v = 0 ∨ M u v = 1 ∨ M u v = -1)

noncomputable def HasEdge {V : Type} [Fintype V] [DecidableEq V]
    (M : Matrix V V ℝ) : Prop :=
  ∃ u v : V, u ≠ v ∧ M u v ≠ 0

def zeroBitVector (ν : ℕ) : Fin ν → Fin 2 := fun _ => 0

def oneBitVector (ν : ℕ) : Fin ν → Fin 2 := fun _ => 1

def IsNepsBasis (ν : ℕ) (B : Finset (Fin ν → Fin 2)) : Prop :=
  zeroBitVector ν ∉ B ∧ ∀ i : Fin ν, ∃ β ∈ B, β i = 1

def strongBasis (ν : ℕ) : Finset (Fin ν → Fin 2) :=
  ({oneBitVector ν} : Finset (Fin ν → Fin 2))

def orderProduct {ν : ℕ} (n : Fin ν → ℕ) : ℕ :=
  ∏ i : Fin ν, n i

noncomputable def HasEigenvalueList {V : Type} [Fintype V] [DecidableEq V]
    (M : Matrix V V ℝ) (lam : V → ℝ) : Prop :=
  M.charpoly = ∏ v : V, (Polynomial.X - Polynomial.C (lam v))

noncomputable def energyFrom {V : Type} [Fintype V] [DecidableEq V]
    (lam : V → ℝ) : ℝ :=
  ∑ v : V, |lam v|

noncomputable def nepsEigenvalues {ν : ℕ} {n : Fin ν → ℕ}
    (B : Finset (Fin ν → Fin 2))
    (lam : (i : Fin ν) → Fin (n i) → ℝ)
    (j : (i : Fin ν) → Fin (n i)) : ℝ :=
  ∑ β ∈ B, ∏ i : Fin ν, (lam i (j i)) ^ bitVal (β i)

noncomputable def nepsEnergyExpression {ν : ℕ} {n : Fin ν → ℕ}
    (B : Finset (Fin ν → Fin 2))
    (lam : (i : Fin ν) → Fin (n i) → ℝ) : ℝ :=
  ∑ j : (i : Fin ν) → Fin (n i), |nepsEigenvalues B lam j|

noncomputable def nepsEnergyBound {ν : ℕ} {n : Fin ν → ℕ}
    (B : Finset (Fin ν → Fin 2))
    (lam : (i : Fin ν) → Fin (n i) → ℝ) : ℝ :=
  ∑ β ∈ B, ∏ i : Fin ν,
    (if β i = 1 then energyFrom (lam i) / (n i : ℝ) else 1)

noncomputable def normalizedProductEnergy {ν : ℕ} {n : Fin ν → ℕ}
    (B : Finset (Fin ν → Fin 2))
    (lam : (i : Fin ν) → Fin (n i) → ℝ) : ℝ :=
  nepsEnergyExpression B lam / (orderProduct n : ℝ)

noncomputable def claim_1 : Prop :=
  ∀ (ν : ℕ), 0 < ν →
  ∀ (n : Fin ν → ℕ), (∀ i : Fin ν, 0 < n i) →
  ∀ (A : (i : Fin ν) → Matrix (Fin (n i)) (Fin (n i)) ℝ),
    (∀ i : Fin ν, IsSimpleSignedAdj (A i)) →
  ∀ (B : Finset (Fin ν → Fin 2)), IsNepsBasis ν B →
  ∀ (lam : (i : Fin ν) → Fin (n i) → ℝ),
    (∀ i : Fin ν, HasEigenvalueList (A i) (lam i)) →
    nepsMatrix A B = nepsFormulaMatrix A B ∧
    HasEigenvalueList (nepsMatrix A B) (nepsEigenvalues B lam) ∧
    energyFrom (nepsEigenvalues B lam) = nepsEnergyExpression B lam ∧
    normalizedProductEnergy B lam ≤ nepsEnergyBound B lam ∧
    (B = strongBasis ν → normalizedProductEnergy B lam = nepsEnergyBound B lam) ∧
    ((∀ i : Fin ν, HasEdge (A i)) →
      (normalizedProductEnergy B lam = nepsEnergyBound B lam ↔ B = strongBasis ν))

end Audit.A3636s10
