import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3636s38

open Classical

noncomputable def signedAdjacency {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (σ : Sym2 V → ℝ) : Matrix V V ℝ :=
  fun i j => if h : G.Adj i j then σ s(i, j) else 0

noncomputable def unsignedAdjacency {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) : Matrix V V ℝ :=
  signedAdjacency G (fun _ => 1)

noncomputable def signedDegreeMatrix {V : Type*} [Fintype V]
    (A : Matrix V V ℝ) : Matrix V V ℝ :=
  Matrix.diagonal (fun i => ∑ j, |A i j|)

noncomputable def signedLaplacian {V : Type*} [Fintype V]
    (A : Matrix V V ℝ) : Matrix V V ℝ :=
  signedDegreeMatrix A - A

noncomputable def signlessLaplacian {V : Type*} [Fintype V]
    (A : Matrix V V ℝ) : Matrix V V ℝ :=
  signedDegreeMatrix A + A

noncomputable def averageDegree {V : Type*} [Fintype V]
    (A : Matrix V V ℝ) : ℝ :=
  ((Finset.univ.sum (fun i => ∑ j, |A i j|)) : ℝ) / Fintype.card V

noncomputable def spectrum {V : Type*} [Fintype V] [DecidableEq V]
    (A : Matrix V V ℝ) : Multiset ℝ :=
  A.charpoly.roots

noncomputable def energy {V : Type*} [Fintype V] [DecidableEq V]
    (A : Matrix V V ℝ) : ℝ :=
  ((spectrum A).map (fun x => |x|)).sum

noncomputable def laplacianEnergy {V : Type*} [Fintype V] [DecidableEq V]
    (A : Matrix V V ℝ) : ℝ :=
  ((spectrum (signedLaplacian A)).map (fun x => |x - averageDegree A|)).sum

noncomputable def signlessLaplacianEnergy {V : Type*} [Fintype V] [DecidableEq V]
    (A : Matrix V V ℝ) : ℝ :=
  ((spectrum (signlessLaplacian A)).map (fun x => |x - averageDegree A|)).sum

noncomputable def completeAdjacency (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  unsignedAdjacency (⊤ : SimpleGraph (Fin n))

noncomputable def completeLineAdjacency (n : ℕ) :
    Matrix (↑(⊤ : SimpleGraph (Fin n)).edgeSet) (↑(⊤ : SimpleGraph (Fin n)).edgeSet) ℝ :=
  unsignedAdjacency (⊤ : SimpleGraph (Fin n)).lineGraph

noncomputable def negativeCompleteLineAdjacency (n : ℕ) :
    Matrix (↑(⊤ : SimpleGraph (Fin n)).edgeSet) (↑(⊤ : SimpleGraph (Fin n)).edgeSet) ℝ :=
  -completeLineAdjacency n

noncomputable def threeValues (a b c : ℝ) (x y z : ℕ) : Multiset ℝ :=
  Multiset.replicate x a + Multiset.replicate y b + Multiset.replicate z c

noncomputable def completeSpectrum (n : ℕ) : Multiset ℝ :=
  Multiset.replicate (n - 1) 0 + {((n : ℝ) - 1)}

noncomputable def claim_1 : Prop :=
  ∀ n : ℕ, 3 ≤ n →
    let m : ℕ := n.choose 2
    let k : ℕ := n - 1
    let An : Matrix (Fin n) (Fin n) ℝ := completeAdjacency n
    let Aneg := negativeCompleteLineAdjacency n
    let Aun := completeLineAdjacency n
    spectrum An = completeSpectrum n ∧
    spectrum Aneg = threeValues
      (-2 * ((n : ℝ) - 2)) (-((n : ℝ) - 3)) 2
      1 (n - 1) ((n - 1).choose 2 - 1) ∧
    spectrum (signedLaplacian Aneg) = threeValues
      (4 * (n : ℝ) - 8) (3 * (n : ℝ) - 7) (2 * (n : ℝ) - 6)
      1 (n - 1) ((n - 1).choose 2 - 1) ∧
    energy Aneg = ((n : ℝ) - 1) * (2 * (n : ℝ) - 5) + 2 * ((n : ℝ) - 3) ∧
    laplacianEnergy Aneg = energy Aneg ∧
    spectrum Aun = threeValues
      (2 * ((n : ℝ) - 2)) ((n : ℝ) - 3) (-2)
      1 (n - 1) ((n - 1).choose 2 - 1) ∧
    spectrum (signedLaplacian Aun) = threeValues
      2 ((n : ℝ) + 1) (2 * (n : ℝ))
      1 (n - 1) ((n - 1).choose 2 - 1) ∧
    energy Aun = energy Aneg ∧
    laplacianEnergy Aun = energy Aneg ∧
    signlessLaplacianEnergy Aun = energy Aneg

end Audit.A3636s38
