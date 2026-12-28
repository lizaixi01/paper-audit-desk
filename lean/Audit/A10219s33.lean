import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10219s33

def rankOneMatrix {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∃ x y : Fin n → ℝ, x ≠ 0 ∧ y ≠ 0 ∧ M = Matrix.of (fun i j => x i * y j)

def agreesOn {n : ℕ} (Ω : Set (Fin n × Fin n))
    (M N : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ i j, (i, j) ∈ Ω → M i j = N i j

def missesRowOrColumn {n : ℕ} (Ω : Set (Fin n × Fin n)) : Prop :=
  (∃ i, ∀ j, (i, j) ∉ Ω) ∨ (∃ j, ∀ i, (i, j) ∉ Ω)

def claim_1 : Prop :=
  ∀ (n : ℕ) (Ω : Set (Fin n × Fin n))
    (M : Matrix (Fin n) (Fin n) ℝ),
    rankOneMatrix M →
    missesRowOrColumn Ω →
    ∃ N : Matrix (Fin n) (Fin n) ℝ,
      rankOneMatrix N ∧ N ≠ M ∧ agreesOn Ω M N

end Audit.A10219s33
