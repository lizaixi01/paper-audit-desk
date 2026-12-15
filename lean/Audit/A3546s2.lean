import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3546s2

def YN (N : ℕ) : Type :=
  { y : Fin N → ℝ // ∀ i, 0 < y i }

def TN (N : ℕ) : Type :=
  { z : (k : Fin N) → { v : Fin (k + 1) → ℝ // ∀ i, 0 < v i } // True }

def Kernel (S T : Type) : Type :=
  S → T → Prop

def claim_1 : Prop :=
  ∀ (N : ℕ), 1 ≤ N →
    ∀ (gamma : ℕ → Fin N → ℝ),
      ∀ (hatTheta : ℕ → ℝ) (theta : Fin N → ℝ),
        ∀ (P : (n : ℕ) → Kernel (YN N) (YN N))
          (Pi : (n : ℕ) → Kernel (TN N) (YN N))
          (K : Kernel (YN N) (TN N)),
          (∀ (m : ℕ) (i : Fin N), 1 ≤ m →
            gamma m i = hatTheta m + theta i ∧ 0 < gamma m i) →
            ∀ (n : ℕ), 1 ≤ n →
              ∀ (y : YN N) (z : TN N),
                (∃ y' : YN N, P n y y' ∧ K y' z) ↔
                (∃ z' : TN N, K y z' ∧ Pi n z' y)

end Audit.A3546s2
