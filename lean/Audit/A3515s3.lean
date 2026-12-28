import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3515s3

noncomputable def basisCountContaining
    (K : Type) (V : Type) [Field K] [AddCommGroup V] [Module K V]
    (M : Finset V) (i j : V) : ℕ :=
  Nat.card {B : Finset V //
    B ⊆ M ∧ i ∈ B ∧ j ∈ B ∧
      LinearIndependent K (fun x : B => (x : V)) ∧
      Submodule.span K (B : Set V) = ⊤}

noncomputable def hrMatrix
    (K : Type) (V : Type) [Field K] [AddCommGroup V] [Module K V]
    (M : Finset V) : Matrix ↥M ↥M ℝ :=
  fun i j =>
    letI : DecidableEq V := Classical.decEq V
    if i = j then 0 else (basisCountContaining K V M i.1 j.1 : ℝ)

def HasExactlyOnePositiveEigenvalue {ι : Type} [Fintype ι]
    (A : Matrix ι ι ℝ) : Prop :=
  ∃ μ : ℝ, 0 < μ ∧
    (∃ v : ι → ℝ, v ≠ 0 ∧ Matrix.mulVec A v = μ • v) ∧
    (∀ ν : ℝ, 0 < ν →
      (∃ v : ι → ℝ, v ≠ 0 ∧ Matrix.mulVec A v = ν • v) → ν = μ) ∧
    (∀ v w : ι → ℝ, v ≠ 0 → w ≠ 0 →
      Matrix.mulVec A v = μ • v →
      Matrix.mulVec A w = μ • w →
      ∃ c : ℝ, w = c • v)

def claim_1 : Prop :=
  ∀ (K : Type) (V : Type) [Field K] [AddCommGroup V] [Module K V]
    (M : Finset V),
    2 ≤ Module.finrank K V →
    Submodule.span K (M : Set V) = ⊤ →
    HasExactlyOnePositiveEigenvalue (hrMatrix K V M)

end Audit.A3515s3
