import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10265s24

def isOrthogonal {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  R.transpose * R = 1 ∧ R * R.transpose = 1

def isDiagonal {m n : ℕ} (D : Matrix (Fin m) (Fin n) ℝ) : Prop :=
  ∀ (i : Fin m) (j : Fin n), i.val ≠ j.val → D i j = 0

def isSingularValueMatrix {m n : ℕ} (S : Matrix (Fin m) (Fin n) ℝ) : Prop :=
  isDiagonal S ∧
    (∀ (i : Fin m) (j : Fin n), i.val = j.val → 0 ≤ S i j)

def inputCorrelation {P N : ℕ} (x : Fin P → Fin N → ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  fun i j => (Finset.univ : Finset (Fin P)).sum (fun μ => x μ i * x μ j)

def inputOutputCorrelation {Nin Nout P : ℕ}
    (x : Fin P → Fin Nin → ℝ) (y : Fin P → Fin Nout → ℝ) :
    Matrix (Fin Nout) (Fin Nin) ℝ :=
  fun i j => (Finset.univ : Finset (Fin P)).sum (fun μ => y μ i * x μ j)

def singularModeValue {d : ℕ} {n : Fin (d + 1) → ℕ}
    (S : Matrix (Fin (n (Fin.last d)))
      (Fin (n (0 : Fin (d + 1)))) ℝ)
    (α : Fin (n (0 : Fin (d + 1))))
    (hα : ∀ i : Fin (d + 1), α.val < n i) : ℝ :=
  S ⟨α.val, hα (Fin.last d)⟩ ⟨α.val, hα (0 : Fin (d + 1))⟩

noncomputable def modeEnergy {d : ℕ} (tau s : ℝ) (a : Fin d → ℝ) : ℝ :=
  (1 / (2 * tau)) *
    (s - (Finset.univ : Finset (Fin d)).prod (fun i => a i)) ^ 2

noncomputable def claim_1 : Prop :=
  ∀ (d P : ℕ) (n : Fin (d + 1) → ℕ),
    (0 < P) →
    (∀ i : Fin (d + 1), 0 < n i) →
    ∀ (x : Fin P → Fin (n (0 : Fin (d + 1))) → ℝ)
      (y : Fin P → Fin (n (Fin.last d)) → ℝ)
      (R : ∀ i : Fin (d + 1), Matrix (Fin (n i)) (Fin (n i)) ℝ)
      (W0 : ∀ i : Fin d,
        Matrix (Fin (n (Fin.succ i))) (Fin (n (Fin.castSucc i))) ℝ)
      (Wbar : ∀ i : Fin d,
        Matrix (Fin (n (Fin.succ i))) (Fin (n (Fin.castSucc i))) ℝ)
      (D : ∀ i : Fin d,
        Matrix (Fin (n (Fin.succ i))) (Fin (n (Fin.castSucc i))) ℝ)
      (S : Matrix (Fin (n (Fin.last d)))
        (Fin (n (0 : Fin (d + 1)))) ℝ)
      (lam tau : ℝ),
      (0 < lam) →
      (tau = 1 / lam) →
      (∀ i : Fin (d + 1), isOrthogonal (R i)) →
      (∀ i : Fin d,
        W0 i = R (Fin.succ i) * Wbar i *
          (R (Fin.castSucc i)).transpose) →
      (∀ i : Fin d, isDiagonal (D i)) →
      (∀ i : Fin d,
        (R (Fin.succ i)).transpose * W0 i * R (Fin.castSucc i) = D i) →
      isSingularValueMatrix S →
      (inputOutputCorrelation x y =
        R (Fin.last d) * S *
          (R (0 : Fin (d + 1))).transpose) →
      (inputCorrelation x = 1) →
      (α : Fin (n (0 : Fin (d + 1)))) →
      (hα : ∀ i : Fin (d + 1), α.val < n i) →
      (a : Fin d → ℝ) →
      modeEnergy tau (singularModeValue S α hα) a =
        (1 / (2 * tau)) *
          (singularModeValue S α hα -
            (Finset.univ : Finset (Fin d)).prod (fun i => a i)) ^ 2

end Audit.A10265s24
