import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Rat.Defs

set_option autoImplicit false

namespace Audit.A2240

def harmonic (j : ℕ) : ℚ := ((List.range j).map (fun i => 1/((i+1 : ℕ) : ℚ))).sum
def minusThree (n : ℕ) : ℚ :=
  ((List.range (n+1)).map (fun (j : ℕ) => (1-3*((n:ℚ)-2*(j:ℚ))*harmonic j)/((n.choose j : ℕ) : ℚ)^3)).sum
def leftSide (n : ℕ) : ℚ :=
  ((n:ℚ)+2)^4*((n:ℚ)+3)^2*minusThree n +
  ((n:ℚ)+1)^3*((n:ℚ)+3)^2*(2*(n:ℚ)+5)*minusThree (n+1)+
  ((n:ℚ)+1)^3*((n:ℚ)+2)^3*minusThree (n+2)
def rightSide (n : ℕ) : ℚ :=
  (20*(n:ℚ)^3+138*(n:ℚ)^2+311*(n:ℚ)+229)*((n:ℚ)+1)^2+
  6*((n:ℚ)+2)^2*((n:ℚ)+3)*(2*(n:ℚ)+5)*((n:ℚ)+1)^3*harmonic n
def claim_1 : Prop := ∀ n : ℕ, leftSide n=rightSide n
def claim_2 : Prop := leftSide 0=458 ∧ rightSide 0=229

theorem refute_claim_1 : ¬ claim_1 := by
  intro h
  exact (by decide +kernel : leftSide 0 ≠ rightSide 0) (h 0)

theorem prove_claim_2 : claim_2 := by unfold claim_2; decide +kernel

end Audit.A2240
