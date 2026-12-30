import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10338s2

def idxSet (n : ℕ) : Finset ℕ := Finset.Icc (1 : ℕ) n

def IsBistochastic {α β : Type} [Fintype α] [Fintype β] (A : Matrix α β ℝ) : Prop :=
  (∀ i j, 0 ≤ A i j) ∧ (∀ i, ∑ j, A i j = 1) ∧ (∀ j, ∑ i, A i j = 1)

def IsTwoBistochastic (n : ℕ)
    (M : Matrix {p : ↥(idxSet n) × ↥(idxSet n) // p.1 ≠ p.2}
                {p : ↥(idxSet n) × ↥(idxSet n) // p.1 ≠ p.2} ℝ) : Prop :=
  (∃ (R : Matrix ↥(idxSet n) ↥(idxSet n) ℝ)
     (Msub : ∀ (i j : ↥(idxSet n)),
       Matrix {x : ↥(idxSet n) // x ≠ i} {y : ↥(idxSet n) // y ≠ j} ℝ),
    IsBistochastic R ∧
    (∀ i j, IsBistochastic (Msub i j)) ∧
    (∀ (i j : ↥(idxSet n)) (i' : {x : ↥(idxSet n) // x ≠ i}) (j' : {y : ↥(idxSet n) // y ≠ j}),
      M ⟨(i, i'.1), Ne.symm i'.2⟩ ⟨(j, j'.1), Ne.symm j'.2⟩ = R i j * Msub i j i' j')) ∧
  (∃ (R' : Matrix ↥(idxSet n) ↥(idxSet n) ℝ)
     (Msub' : ∀ (i' j' : ↥(idxSet n)),
       Matrix {x : ↥(idxSet n) // x ≠ i'} {y : ↥(idxSet n) // y ≠ j'} ℝ),
    IsBistochastic R' ∧
    (∀ i' j', IsBistochastic (Msub' i' j')) ∧
    (∀ (i' j' : ↥(idxSet n)) (i : {x : ↥(idxSet n) // x ≠ i'}) (j : {y : ↥(idxSet n) // y ≠ j'}),
      M ⟨(i.1, i'), i.2⟩ ⟨(j.1, j'), j.2⟩ = R' i' j' * Msub' i' j' i j))

noncomputable def permTwoMatrix (n : ℕ) (π : Equiv.Perm ↥(idxSet n)) :
    Matrix {p : ↥(idxSet n) × ↥(idxSet n) // p.1 ≠ p.2}
           {p : ↥(idxSet n) × ↥(idxSet n) // p.1 ≠ p.2} ℝ :=
  Matrix.of (fun p q => if π p.1.1 = q.1.1 ∧ π p.1.2 = q.1.2 then (1 : ℝ) else 0)

def claim_1 : Prop :=
  ∀ (n : ℕ)
    (M : Matrix {p : ↥(idxSet n) × ↥(idxSet n) // p.1 ≠ p.2}
                {p : ↥(idxSet n) × ↥(idxSet n) // p.1 ≠ p.2} ℝ),
    IsTwoBistochastic n M ↔ M ∈ convexHull ℝ (Set.range (permTwoMatrix n))

end Audit.A10338s2
