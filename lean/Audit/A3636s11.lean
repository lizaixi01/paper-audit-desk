import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3636s11

noncomputable def idMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => if i = j then (1 : ℝ) else 0

noncomputable def kronSum {ν : ℕ} {n : Fin ν → ℕ}
    (A : (i : Fin ν) → Matrix (Fin (n i)) (Fin (n i)) ℝ) :
    Matrix ((i : Fin ν) → Fin (n i)) ((i : Fin ν) → Fin (n i)) ℝ :=
  fun x y =>
    Finset.sum Finset.univ (fun i : Fin ν =>
      Finset.prod Finset.univ (fun j : Fin ν =>
        (if j = i then A j else idMatrix (n j)) (x j) (y j)))

noncomputable def cartesianAdj {ν : ℕ} {n : Fin ν → ℕ}
    (A : (i : Fin ν) → Matrix (Fin (n i)) (Fin (n i)) ℝ) :
    Matrix ((i : Fin ν) → Fin (n i)) ((i : Fin ν) → Fin (n i)) ℝ :=
  fun x y =>
    Finset.sum Finset.univ (fun i : Fin ν =>
      A i (x i) (y i) *
        Finset.prod (Finset.univ.erase i) (fun j : Fin ν =>
          if x j = y j then (1 : ℝ) else 0))

noncomputable def IsSignedAdjacency {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (∀ i j : Fin n, A i j = A j i) ∧
  (∀ i : Fin n, A i i = 0) ∧
  (∀ i j : Fin n, A i j = 0 ∨ A i j = 1 ∨ A i j = -1)

noncomputable def HasEdge {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∃ i j : Fin n, i ≠ j ∧ A i j ≠ 0

noncomputable def HasEigenvalues {α : Type*} [Fintype α]
    (M : Matrix α α ℝ) (lam : α → ℝ) : Prop :=
  letI : DecidableEq α := Classical.decEq α
  M.charpoly =
    Finset.prod Finset.univ (fun i : α => Polynomial.X - Polynomial.C (lam i))

noncomputable def eigenEnergy {α : Type*} [Fintype α] (lam : α → ℝ) : ℝ :=
  Finset.sum Finset.univ (fun j => |lam j|)

noncomputable def eigenSumFamily {ν : ℕ} {n : Fin ν → ℕ}
    (lam : (i : Fin ν) → Fin (n i) → ℝ) :
    ((i : Fin ν) → Fin (n i)) → ℝ :=
  fun j => Finset.sum Finset.univ (fun i : Fin ν => lam i (j i))

noncomputable def productOrder {ν : ℕ} (n : Fin ν → ℕ) : ℕ :=
  Finset.prod Finset.univ (fun i : Fin ν => n i)

noncomputable def claim_1 : Prop :=
  ∀ (ν : ℕ), 1 ≤ ν →
  ∀ (n : Fin ν → ℕ), (∀ i : Fin ν, 0 < n i) →
  ∀ (A : (i : Fin ν) → Matrix (Fin (n i)) (Fin (n i)) ℝ),
    (∀ i : Fin ν, IsSignedAdjacency (A i)) →
  ∀ (lam : (i : Fin ν) → Fin (n i) → ℝ),
    (∀ i : Fin ν, HasEigenvalues (A i) (lam i)) →
    (cartesianAdj A = kronSum A) ∧
    HasEigenvalues (cartesianAdj A) (eigenSumFamily lam) ∧
    (eigenEnergy (eigenSumFamily lam) =
      Finset.sum Finset.univ (fun j : (i : Fin ν) → Fin (n i) =>
        |Finset.sum Finset.univ (fun i : Fin ν => lam i (j i))|)) ∧
    (eigenEnergy (eigenSumFamily lam) / (productOrder n : ℝ) ≤
      Finset.sum Finset.univ (fun i : Fin ν =>
        eigenEnergy (lam i) / (n i : ℝ))) ∧
    ((2 ≤ ν ∧ ∃ i j : Fin ν, i ≠ j ∧ HasEdge (A i) ∧ HasEdge (A j)) →
      eigenEnergy (eigenSumFamily lam) / (productOrder n : ℝ) <
        Finset.sum Finset.univ (fun i : Fin ν =>
          eigenEnergy (lam i) / (n i : ℝ)))

end Audit.A3636s11
