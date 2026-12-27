import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3636s15

def cvetSimpleAdj {n : ℕ} (A : Fin n → Fin n → Bool) : Prop :=
  (∀ v : Fin n, A v v = false) ∧
    (∀ v w : Fin n, A v w = A w v)

noncomputable def cvetAdjMatrix {n : ℕ} (A : Fin n → Fin n → Bool) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of (fun v w => if A v w then (1 : ℝ) else 0)

noncomputable def cvetMatPow01 {n : ℕ} (b : Bool)
    (M : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  if b then M else Matrix.diagonal (fun _ : Fin n => (1 : ℝ))

noncomputable def cvetKronFamily {ν : ℕ} {n : Fin ν → ℕ}
    (M : (i : Fin ν) → Matrix (Fin (n i)) (Fin (n i)) ℝ) :
    Matrix ((i : Fin ν) → Fin (n i)) ((i : Fin ν) → Fin (n i)) ℝ :=
  Matrix.of (fun x y =>
    (Finset.univ : Finset (Fin ν)).prod (fun i : Fin ν => M i (x i) (y i)))

noncomputable def cvetDegreeMatrix {α : Type*} [Fintype α] [DecidableEq α]
    (M : Matrix α α ℝ) : Matrix α α ℝ :=
  Matrix.diagonal (fun v : α =>
    (Finset.univ : Finset α).sum (fun w : α => M v w))

noncomputable def cvetAverageDegree {α : Type*} [Fintype α]
    (M : Matrix α α ℝ) : ℝ :=
  ((Finset.univ : Finset α).sum (fun v : α =>
    (Finset.univ : Finset α).sum (fun w : α => M v w))) /
    (Fintype.card α : ℝ)

noncomputable def cvetNepsAdjMatrix {ν : ℕ} {n : Fin ν → ℕ}
    (G : (i : Fin ν) → Fin (n i) → Fin (n i) → Bool)
    (B : Finset (Fin ν → Bool)) :
    Matrix ((i : Fin ν) → Fin (n i)) ((i : Fin ν) → Fin (n i)) ℝ :=
  B.sum (fun β : Fin ν → Bool =>
    cvetKronFamily (fun i : Fin ν =>
      cvetMatPow01 (β i) (cvetAdjMatrix (G i))))

noncomputable def cvetCartesianBasis (ν : ℕ) : Finset (Fin ν → Bool) :=
  (Finset.univ : Finset (Fin ν → Bool)).filter (fun β : Fin ν → Bool =>
    ((Finset.univ : Finset (Fin ν)).sum
      (fun i : Fin ν => if β i then (1 : ℕ) else 0)) = 1)

noncomputable def cvetCartesianDegreeMatrix {ν : ℕ} {n : Fin ν → ℕ}
    (G : (i : Fin ν) → Fin (n i) → Fin (n i) → Bool) :
    Matrix ((i : Fin ν) → Fin (n i)) ((i : Fin ν) → Fin (n i)) ℝ :=
  (Finset.univ : Finset (Fin ν)).sum (fun i : Fin ν =>
    cvetKronFamily (fun j : Fin ν =>
      if j = i then cvetDegreeMatrix (cvetAdjMatrix (G j))
      else Matrix.diagonal (fun _ : Fin (n j) => (1 : ℝ))))

def claim_1 : Prop :=
  ∀ (ν : ℕ), 0 < ν →
  ∀ (n : Fin ν → ℕ), (∀ i : Fin ν, 0 < n i) →
  ∀ (G : (i : Fin ν) → Fin (n i) → Fin (n i) → Bool),
    (∀ i : Fin ν, cvetSimpleAdj (G i)) →
  ∀ (B : Finset (Fin ν → Bool)),
    (∀ β : Fin ν → Bool, β ∈ B → ∃ i : Fin ν, β i = true) →
    (∀ i : Fin ν, ∃ β : Fin ν → Bool, β ∈ B ∧ β i = true) →
    (cvetDegreeMatrix (cvetNepsAdjMatrix G B) =
      B.sum (fun β : Fin ν → Bool =>
        cvetKronFamily (fun i : Fin ν =>
          cvetMatPow01 (β i) (cvetDegreeMatrix (cvetAdjMatrix (G i)))))) ∧
    (cvetAverageDegree (cvetNepsAdjMatrix G B) =
      B.sum (fun β : Fin ν → Bool =>
        (Finset.univ : Finset (Fin ν)).prod (fun i : Fin ν =>
          if β i then cvetAverageDegree (cvetAdjMatrix (G i)) else (1 : ℝ)))) ∧
    (cvetDegreeMatrix (cvetNepsAdjMatrix G (cvetCartesianBasis ν)) =
      cvetCartesianDegreeMatrix G) ∧
    (cvetAverageDegree (cvetNepsAdjMatrix G (cvetCartesianBasis ν)) =
      (Finset.univ : Finset (Fin ν)).sum
        (fun i : Fin ν => cvetAverageDegree (cvetAdjMatrix (G i))))

end Audit.A3636s15
