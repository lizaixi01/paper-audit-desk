import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3636s8

noncomputable def multiKronecker {ν : ℕ} {m n : Fin ν → ℕ}
    (M : (i : Fin ν) → Matrix (Fin (m i)) (Fin (n i)) ℂ) :
    Matrix ((i : Fin ν) → Fin (m i)) ((i : Fin ν) → Fin (n i)) ℂ :=
  Matrix.of (fun (j : (i : Fin ν) → Fin (m i)) (k : (i : Fin ν) → Fin (n i)) =>
    ∏ i : Fin ν, M i (j i) (k i))

def hasEigenvalues {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) (ev : ι → ℂ) : Prop :=
  Matrix.charpoly M = ∏ j : ι, (Polynomial.X - Polynomial.C (ev j))

open Classical in
def claim_1 : Prop :=
  ∀ (ν : ℕ), 1 ≤ ν →
  ∀ (n : Fin ν → ℕ), (∀ i : Fin ν, 1 ≤ n i) →
  ∀ (A : (i : Fin ν) → Matrix (Fin (n i)) (Fin (n i)) ℂ)
    (ev : (i : Fin ν) → Fin (n i) → ℂ),
    (∀ i : Fin ν, hasEigenvalues (A i) (ev i)) →
    (∀ (k : Fin ν → ℕ),
      hasEigenvalues
        (multiKronecker (fun i => (A i) ^ (k i)))
        (fun j => ∏ i : Fin ν, (ev i (j i)) ^ (k i))) ∧
    (∀ (q : ℕ), 1 ≤ q → ∀ (k : Fin q → Fin ν → ℕ),
      hasEigenvalues
        (∑ p : Fin q, multiKronecker (fun i => (A i) ^ (k p i)))
        (fun j => ∑ p : Fin q, (∏ i : Fin ν, (ev i (j i)) ^ (k p i))))

end Audit.A3636s8
