import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10219s38

def stdBasisVec (n : ℕ) (i : Fin n) : Fin n → ℝ :=
  fun j => if j = i then 1 else 0

def rankOneOuter {n : ℕ} (u v : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => u i * v j

noncomputable def matrixRank {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : ℕ :=
  Module.finrank ℝ (LinearMap.range (Matrix.mulVecLin A))

def agreesOn {n : ℕ} (Ω : Set (Fin n × Fin n))
    (A B : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ p, p ∈ Ω → A p.1 p.2 = B p.1 p.2

def claim_1 : Prop :=
  ∀ (n : ℕ) (hn : 0 < n) (v : Fin n → ℝ),
    (∑ j : Fin n, (v j) ^ 2 = 1) →
    let i0 : Fin n := ⟨0, hn⟩
    let e : Fin n → ℝ := stdBasisVec n i0
    let M : Matrix (Fin n) (Fin n) ℝ := rankOneOuter e v
    matrixRank M = 1 ∧
    (∀ j : Fin n, M i0 j = v j) ∧
    (∀ i : Fin n, i ≠ i0 → ∀ j : Fin n, M i j = 0) ∧
    (∀ Ω : Set (Fin n × Fin n),
      (∃ j : Fin n, (i0, j) ∉ Ω) →
        ∃ M' : Matrix (Fin n) (Fin n) ℝ,
          matrixRank M' = 1 ∧
          agreesOn Ω M' M ∧
          M' ≠ M)

end Audit.A10219s38
