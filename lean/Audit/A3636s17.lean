import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3636s17

def sgIsAdj {V : Type} (A : V → V → ℤ) : Prop :=
  (∀ u v : V, A u v = A v u) ∧
  (∀ v : V, A v v = 0) ∧
  (∀ u v : V, A u v = 0 ∨ A u v = 1 ∨ A u v = -1)

def sgHasEdge {V : Type} (A : V → V → ℤ) : Prop :=
  ∃ u v : V, A u v ≠ 0

def sgDegree {V : Type} [Fintype V] [DecidableEq V]
    (A : V → V → ℤ) (v : V) : ℕ :=
  (Finset.univ : Finset V).sum (fun u => if A v u = 0 then 0 else 1)

def sgLapMatrix {V : Type} [Fintype V] [DecidableEq V]
    (A : V → V → ℤ) : Matrix V V ℤ :=
  fun v w => (if v = w then (sgDegree A v : ℤ) else 0) - A v w

noncomputable def sgLapMatrixC {V : Type} [Fintype V] [DecidableEq V]
    (A : V → V → ℤ) : Matrix V V ℂ :=
  fun v w => ((sgLapMatrix A v w : ℤ) : ℂ)

noncomputable def sgEigList {V : Type} [Fintype V] [DecidableEq V]
    (M : Matrix V V ℂ) : List ℂ :=
  M.charpoly.roots.toList

noncomputable def sgListGetD : List ℂ → ℕ → ℂ → ℂ
  | [], _, d => d
  | x :: _, 0, _ => x
  | _ :: xs, k + 1, d => sgListGetD xs k d

noncomputable def sgEigAt {V : Type} [Fintype V] [DecidableEq V]
    (M : Matrix V V ℂ) (j : Fin (Fintype.card V)) : ℂ :=
  sgListGetD (sgEigList M) j.1 0

noncomputable def sgLapEigAt {V : Type} [Fintype V] [DecidableEq V]
    (A : V → V → ℤ) (j : Fin (Fintype.card V)) : ℂ :=
  sgEigAt (sgLapMatrixC A) j

def sgEdgeCount {V : Type} [Fintype V] [DecidableEq V]
    (A : V → V → ℤ) : ℕ :=
  ((Finset.univ : Finset V).sum (fun v => sgDegree A v)) / 2

noncomputable def sgAverageDegree {V : Type} [Fintype V] [DecidableEq V]
    (A : V → V → ℤ) : ℝ :=
  (2 * (sgEdgeCount A : ℝ)) / (Fintype.card V : ℝ)

noncomputable def sgLaplacianEnergy {V : Type} [Fintype V] [DecidableEq V]
    (A : V → V → ℤ) : ℝ :=
  (Finset.univ : Finset (Fin (Fintype.card V))).sum
    (fun j => ‖sgLapEigAt A j - (sgAverageDegree A : ℂ)‖)

def sgCartAdj {ν : ℕ} {V : Fin ν → Type}
    [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    (A : (i : Fin ν) → V i → V i → ℤ)
    (u v : (i : Fin ν) → V i) : ℤ :=
  (Finset.univ : Finset (Fin ν)).sum
    (fun i => if (∀ j : Fin ν, j ≠ i → u j = v j)
              then A i (u i) (v i)
              else 0)

def claim_1 : Prop :=
  ∀ (ν : ℕ), 0 < ν →
  ∀ (V : Fin ν → Type)
    [∀ i, Fintype (V i)]
    [∀ i, DecidableEq (V i)]
    (A : (i : Fin ν) → V i → V i → ℤ),
    (∀ i : Fin ν, 0 < Fintype.card (V i)) →
    (∀ i : Fin ν, sgIsAdj (A i)) →
    let productAdj := sgCartAdj A;
    let productOrder := Fintype.card ((i : Fin ν) → V i);
    let productEnergy := sgLaplacianEnergy productAdj;
    let productAverage := sgAverageDegree productAdj;
    let leftBound := (1 / (productOrder : ℝ)) * productEnergy;
    let rightBound :=
      (Finset.univ : Finset (Fin ν)).sum
        (fun i => (1 / (Fintype.card (V i) : ℝ)) * sgLaplacianEnergy (A i));
    let spectrumSum :=
      (Finset.univ : Finset ((i : Fin ν) → Fin (Fintype.card (V i)))).sum
        (fun j => ‖
          ((Finset.univ : Finset (Fin ν)).sum
            (fun i => sgLapEigAt (A i) (j i))) - (productAverage : ℂ)‖);
    ((productEnergy = spectrumSum) ∧
     leftBound ≤ rightBound ∧
     ((ν ≠ 1 ∧ ∃ i j : Fin ν, i ≠ j ∧ sgHasEdge (A i) ∧ sgHasEdge (A j)) →
       leftBound < rightBound))

end Audit.A3636s17
