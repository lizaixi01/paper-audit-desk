import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A6852

def bitAt (i j : ℕ) : ℕ := i / 2 ^ j % 2

def omegaOf {K : Type} [Field K] {r : ℕ} (v : Fin r → K) (i : ℕ) : K :=
  ∑ j : Fin r, (bitAt i (j : ℕ) : K) * v j

noncomputable def wPoly {K : Type} [Field K] (ω : ℕ → K) (j : ℕ) : Polynomial K :=
  ∏ l ∈ Finset.range (2 ^ j), (Polynomial.X + Polynomial.C (ω l))

theorem natDegree_wPoly {K : Type} [Field K] (ω : ℕ → K) (j : ℕ) :
    (wPoly ω j).natDegree = 2 ^ j := by
  unfold wPoly
  rw [Polynomial.natDegree_prod]
  · simp [Polynomial.natDegree_X_add_C]
  · intro l _
    exact (Polynomial.monic_X_add_C _).ne_zero

def claim_7 : Prop :=
  ∀ (K : Type) [Field K] [CharP K 2] [Algebra (ZMod 2) K] (r : ℕ) (v : Fin r → K),
    LinearIndependent (ZMod 2) v → ∀ j : ℕ, j < r → (wPoly (omegaOf v) j).natDegree = 2 ^ j

theorem prove_claim_7 : claim_7 := by
  intro K _ _ _ r v _ j _
  exact natDegree_wPoly (omegaOf v) j

end Audit.A6852
