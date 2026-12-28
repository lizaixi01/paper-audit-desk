import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10219s49

noncomputable def unitaryCoherence (n : ℕ) (U : Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  (n : ℝ) * sSup (Set.range (fun p : Fin n × Fin n => Complex.normSq (U p.1 p.2)))

def isUnitaryMatrix (n : ℕ) (U : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  U * Matrix.conjTranspose U = 1 ∧ Matrix.conjTranspose U * U = 1

def hasEqualEntryMagnitudes (n : ℕ) (U : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  ∀ i j k l : Fin n, Complex.normSq (U i j) = Complex.normSq (U k l)

def claim_1 : Prop :=
  ∀ n : ℕ, 0 < n →
    (∀ U : Matrix (Fin n) (Fin n) ℂ,
      isUnitaryMatrix n U →
        1 ≤ unitaryCoherence n U ∧
        unitaryCoherence n U ≤ (n : ℝ) ∧
        (hasEqualEntryMagnitudes n U → unitaryCoherence n U = 1)) ∧
    unitaryCoherence n (1 : Matrix (Fin n) (Fin n) ℂ) = (n : ℝ)

end Audit.A10219s49
