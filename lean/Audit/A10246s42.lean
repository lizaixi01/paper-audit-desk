import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10246s42

def quadTrustRegion {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ) (δ : ℝ) : Set (Fin n → ℝ) :=
  {x | dotProduct x (Matrix.mulVec H x) ≤ δ}

def linearHalfspace {n : ℕ} (b : Fin n → ℝ) (c : ℝ) : Set (Fin n → ℝ) :=
  {x | dotProduct b x + c ≤ 0}

noncomputable def lqclpValue {n : ℕ} (g : Fin n → ℝ) (S : Set (Fin n → ℝ)) : ℝ :=
  sInf ((fun x => dotProduct g x) '' S)

def lqclpMinimizers {n : ℕ} (g : Fin n → ℝ) (S : Set (Fin n → ℝ)) : Set (Fin n → ℝ) :=
  {x | x ∈ S ∧ ∀ y, y ∈ S → dotProduct g x ≤ dotProduct g y}

def claim_1 : Prop :=
  ∀ (n : ℕ) (g b : Fin n → ℝ) (c δ : ℝ) (H : Matrix (Fin n) (Fin n) ℝ),
    δ > 0 → Matrix.transpose H = H → Matrix.PosDef H →
      let s : ℝ := dotProduct b (Matrix.mulVec H⁻¹ b);
      (c ^ 2 / s - δ > 0 ∧ c < 0 →
        quadTrustRegion H δ ⊆ linearHalfspace b c ∧
        linearHalfspace b c ∩ quadTrustRegion H δ = quadTrustRegion H δ ∧
        lqclpValue g (linearHalfspace b c ∩ quadTrustRegion H δ) =
          lqclpValue g (quadTrustRegion H δ) ∧
        lqclpMinimizers g (linearHalfspace b c ∩ quadTrustRegion H δ) =
          lqclpMinimizers g (quadTrustRegion H δ)) ∧
      (c ^ 2 / s - δ > 0 ∧ c > 0 →
        quadTrustRegion H δ ∩ linearHalfspace b c = ∅)

end Audit.A10246s42
