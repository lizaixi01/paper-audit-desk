import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3836s9

/-- Rank of a subset of points. -/
noncomputable def Rk {F : Type*} [Field F] {k n : ℕ} (c : Fin n → (Fin k → F))
    (S : Finset (Fin n)) : ℕ :=
  Module.finrank F (Submodule.span F (Set.range (fun j : {x // x ∈ S} => c j.val)))

/-- The distance condition of Fact 1. -/
def distCondition {F : Type*} [Field F] {k n : ℕ} (c : Fin n → (Fin k → F)) (d : ℕ) : Prop :=
  ∀ S : Finset (Fin n), Rk c S ≤ k - 1 → S.card ≤ n - d

/-- Point `c i` has locality at most `r`. -/
def hasLoc {F : Type*} [Field F] {k n : ℕ} (c : Fin n → (Fin k → F)) (i : Fin n) (r : ℕ) : Prop :=
  ∃ (R : Finset (Fin n)) (μ : Fin n → F), R.card = r ∧ c i = ∑ j ∈ R, μ j • c j

/-- The code has locality `r`. -/
def hasLocality {F : Type*} [Field F] {k n : ℕ} (r : ℕ) (c : Fin n → (Fin k → F)) : Prop :=
  ∀ i : Fin n, hasLoc c i r

def claim_1 : Prop := ∀ (n k d r : ℕ), 2 < d → d < r + 3 → r ∣ k →
  n = k + k / r + (d - 2) →
  ∀ (F : Type) (_ : Field F), ¬ ∃ (c : Fin n → (Fin k → F)),
    Rk c Finset.univ = k ∧ distCondition c d ∧ hasLocality r c

end Audit.A3836s9
