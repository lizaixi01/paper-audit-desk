import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10903s24

noncomputable def rayleigh {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (v : Fin n → ℝ) : ℝ :=
  (∑ i : Fin m, (∑ j : Fin n, A i j * v j) ^ 2) /
    (∑ j : Fin n, (v j) ^ 2)

noncomputable def sigmaSq {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (q : ℕ) : ℝ :=
  if q = 0 ∨ n < q then 0
  else
    sSup {x : ℝ |
      ∃ H : Submodule ℝ (Fin n → ℝ),
        Module.finrank ℝ H = q ∧
        x = sInf {t : ℝ |
          ∃ v : Fin n → ℝ,
            v ≠ 0 ∧ v ∈ H ∧ t = rayleigh A v}}

noncomputable def sigma {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (q : ℕ) : ℝ :=
  Real.sqrt (sigmaSq A q)

noncomputable def matrixRank {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) : ℕ :=
  Module.finrank ℝ (LinearMap.range (Matrix.mulVecLin A))

def rowDegree {m n : ℕ}
    (E : Finset (Fin m × Fin n)) (i : Fin m) : ℕ :=
  (E.filter fun p => p.1 = i).card

def colDegree {m n : ℕ}
    (E : Finset (Fin m × Fin n)) (j : Fin n) : ℕ :=
  (E.filter fun p => p.2 = j).card

def trimEntry {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) ℝ)
    (E : Finset (Fin m × Fin n))
    (i : Fin m) (j : Fin n) : ℝ :=
  if (i, j) ∈ E ∧
      m * rowDegree E i ≤ 2 * E.card ∧
      n * colDegree E j ≤ 2 * E.card
  then M i j
  else 0

def trimMatrix {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) ℝ)
    (E : Finset (Fin m × Fin n)) :
    Matrix (Fin m) (Fin n) ℝ :=
  fun i j => trimEntry M E i j

noncomputable def epsilonValue (m n k : ℕ) : ℝ :=
  (k : ℝ) / Real.sqrt ((m : ℝ) * (n : ℝ))

noncomputable def alphaValue (m n : ℕ) : ℝ :=
  (m : ℝ) / (n : ℝ)

noncomputable def uniformProb {m n : ℕ} (k : ℕ)
    (P : Finset (Fin m × Fin n) → Prop) : ℝ :=
  letI := Classical.decPred P
  let allSets : Finset (Finset (Fin m × Fin n)) :=
    Finset.univ.filter fun E => E.card = k
  let goodSets : Finset (Finset (Fin m × Fin n)) :=
    allSets.filter fun E => P E
  (goodSets.card : ℝ) / (allSets.card : ℝ)

def claim_1 : Prop :=
  ∃ C : ℝ, C > 0 ∧
  ∀ (m n r k : ℕ) (Mmax : ℝ)
    (M : Matrix (Fin m) (Fin n) ℝ),
    0 < n →
    n ≤ m →
    0 < r →
    r < n →
    0 < k →
    k ≤ m * n →
    matrixRank M = r →
    (∀ i j, |M i j| ≤ Mmax) →
    3 * C * Mmax *
        Real.sqrt (alphaValue m n / epsilonValue m n k) < sigma M r →
    uniformProb k
      (fun E =>
        sigma (trimMatrix M E) (r + 1) <
          (1 / 2 : ℝ) * sigma (trimMatrix M E) r) >
      1 - 1 / (n : ℝ) ^ 3

end Audit.A10903s24
