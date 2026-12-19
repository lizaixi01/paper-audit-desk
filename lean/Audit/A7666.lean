import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A7666

def bitAt (i j : ℕ) : ℕ := i / 2 ^ j % 2

def omegaOf {K : Type} [Field K] {r : ℕ} (v : Fin r → K) (i : ℕ) : K :=
  ∑ j : Fin r, (bitAt i (j : ℕ) : K) * v j

noncomputable def wPoly {K : Type} [Field K] (ω : ℕ → K) (j : ℕ) : Polynomial K :=
  ∏ l ∈ Finset.range (2 ^ j), (Polynomial.X + Polynomial.C (ω l))

theorem natDegree_wPoly {K : Type} [Field K] (ω : ℕ → K) (j : ℕ) :
    (wPoly ω j).natDegree = 2 ^ j := by
  unfold wPoly
  rw [Polynomial.natDegree_prod]
  · simp
  · intro l _
    exact (Polynomial.monic_X_add_C _).ne_zero

def claim_7 : Prop :=
  ∀ (K : Type) [Field K] [Fintype K] [CharP K 2] [Algebra (ZMod 2) K] (r : ℕ) (hr : 1 ≤ r)
    (hcard : Fintype.card K = 2 ^ r) (v : Module.Basis (Fin r) (ZMod 2) K) (j : ℕ), j < r →
      (wPoly (fun i => omegaOf (fun t => v t) i) j).natDegree = 2 ^ j

theorem prove_claim_7 : claim_7 := by
  intro K _ _ _ _ r _ _ v j _
  exact natDegree_wPoly (fun i => omegaOf (fun t => v t) i) j

end Audit.A7666
