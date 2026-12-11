import Mathlib.Data.Int.Basic

set_option autoImplicit false

namespace Audit.A2214

def semigroupH (n : ℤ) : Prop :=
  ∃ a b c d : ℕ, n=5*(a:ℤ)+8*(b:ℤ)+11*(c:ℤ)+12*(d:ℤ)

def aperyH (n : ℤ) : Prop := semigroupH n ∧ ¬ semigroupH (n-5)

def pseudoFrobeniusH (n : ℤ) : Prop :=
  ¬ semigroupH n ∧ ∀ h : ℤ, 0<h → semigroupH h → semigroupH (n+h)

def claim_1 : Prop := ∀ n : ℤ, n ∈ ([0,8,11,12,16] : List ℤ) ↔ aperyH n
def claim_2 : Prop := ∀ n : ℤ, n ∈ ([6,7,11] : List ℤ) ↔ pseudoFrobeniusH n

theorem refute_claim_1 : ¬ claim_1 := by
  intro h
  have ha := (h 16).mp (by decide)
  exact ha.2 ⟨0,0,1,0,by decide⟩

theorem refute_claim_2 : ¬ claim_2 := by
  intro h
  have hf := (h 11).mp (by decide)
  exact hf.1 ⟨0,0,1,0,by decide⟩

end Audit.A2214
