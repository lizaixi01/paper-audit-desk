import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10234s46

noncomputable def euclideanNorm (p : ℕ) (x : Fin p → ℝ) : ℝ :=
  Real.sqrt ((Finset.univ : Finset (Fin p)).sum (fun i : Fin p => (x i) ^ 2))

noncomputable def sampleDistance (d n : ℕ) (Z : Fin n → Fin d → ℝ) (k l : Fin n) : ℝ :=
  euclideanNorm d (fun j : Fin d => Z k j - Z l j)

noncomputable def rowAverage (d n : ℕ) (Z : Fin n → Fin d → ℝ) (k : Fin n) : ℝ :=
  (1 : ℝ) / (n : ℝ) *
    (Finset.univ : Finset (Fin n)).sum
      (fun l : Fin n => sampleDistance d n Z k l)

noncomputable def columnAverage (d n : ℕ) (Z : Fin n → Fin d → ℝ) (l : Fin n) : ℝ :=
  (1 : ℝ) / (n : ℝ) *
    (Finset.univ : Finset (Fin n)).sum
      (fun k : Fin n => sampleDistance d n Z k l)

noncomputable def grandAverage (d n : ℕ) (Z : Fin n → Fin d → ℝ) : ℝ :=
  (1 : ℝ) / ((n : ℝ) ^ 2) *
    (Finset.univ : Finset (Fin n)).sum
      (fun k : Fin n =>
        (Finset.univ : Finset (Fin n)).sum
          (fun l : Fin n => sampleDistance d n Z k l))

noncomputable def centeredDistance (d n : ℕ) (Z : Fin n → Fin d → ℝ)
    (k l : Fin n) : ℝ :=
  sampleDistance d n Z k l - rowAverage d n Z k - columnAverage d n Z l +
    grandAverage d n Z

noncomputable def VnSq (p q n : ℕ)
    (X : Fin n → Fin p → ℝ) (Y : Fin n → Fin q → ℝ) : ℝ :=
  (1 : ℝ) / ((n : ℝ) ^ 2) *
    (Finset.univ : Finset (Fin n)).sum
      (fun k : Fin n =>
        (Finset.univ : Finset (Fin n)).sum
          (fun l : Fin n =>
            centeredDistance p n X k l * centeredDistance q n Y k l))

noncomputable def statistic_nVnSq (p q n : ℕ)
    (X : Fin n → Fin p → ℝ) (Y : Fin n → Fin q → ℝ) : ℝ :=
  (n : ℝ) * VnSq p q n X Y

def directComputationTimeForStatistic (p q n : ℕ) : ℕ :=
  n * n * (p + q + 16) + 1

def directComputationSpaceForStatistic (p q n : ℕ) : ℕ :=
  n * n * 4 + n * (p + q) + 1

def IsBigOQuadratic (f : ℕ → ℕ) : Prop :=
  ∃ C N : ℕ, 0 < C ∧ ∀ n : ℕ, N ≤ n → f n ≤ C * (n * n)

def claim_1 : Prop :=
  ∀ p q : ℕ, 0 < p → 0 < q →
    IsBigOQuadratic (fun n : ℕ => directComputationTimeForStatistic p q n) ∧
    IsBigOQuadratic (fun n : ℕ => directComputationSpaceForStatistic p q n)

end Audit.A10234s46
