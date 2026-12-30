import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2678s5

def bracket (m : ℕ) : Finset ℕ :=
  Finset.Icc 1 m

def isSetPartition (r : ℕ) (U : Finset ℕ) (S : ℕ → Finset ℕ) : Prop :=
  (∀ j ∈ bracket r, S j ⊆ U) ∧
  (∀ j ∈ bracket r, ∀ k ∈ bracket r, j ≠ k → Disjoint (S j) (S k)) ∧
  (bracket r).biUnion S = U

noncomputable def eucNorm {d : ℕ} (x : Fin d → ℂ) : ℝ :=
  Real.sqrt (∑ a : Fin d, ‖x a‖ ^ 2)

def outerProd {d : ℕ} (v : Fin d → ℂ) : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.of fun a b => v a * star (v b)

noncomputable def matOpNorm {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  sSup {t : ℝ | ∃ x : Fin d → ℂ, eucNorm x = 1 ∧ t = eucNorm (Matrix.mulVec M x)}

def claim_1 : Prop :=
  ∀ (r d m : ℕ) (δ : ℝ), 0 < r →
    ∀ (u : ℕ → Fin d → ℂ),
      (∑ i ∈ bracket m, outerProd (u i)) = (1 : Matrix (Fin d) (Fin d) ℂ) →
      (∀ i ∈ bracket m, eucNorm (u i) ^ 2 ≤ δ) →
      ∃ S : ℕ → Finset ℕ,
        isSetPartition r (bracket m) S ∧
        ∀ j ∈ bracket r,
          matOpNorm (∑ i ∈ S j, outerProd (u i)) ≤
            (1 / Real.sqrt (r : ℝ) + Real.sqrt δ) ^ 2

end Audit.A2678s5
