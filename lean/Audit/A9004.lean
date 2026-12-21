import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A9004

def IsNumericalSemigroup (H : Set ℕ) : Prop :=
  0 ∈ H ∧ (∀ a ∈ H, ∀ b ∈ H, a + b ∈ H) ∧ (Set.univ \ H).Finite

def Gaps (H : Set ℕ) : Set ℕ := {x | x ∉ H}

noncomputable def Genus (H : Set ℕ) : ℕ := Nat.card (Gaps H)

noncomputable def Frobenius (H : Set ℕ) : ℕ := sSup (Gaps H)

def InH (H : Set ℕ) (z : ℤ) : Prop := ∃ h : ℕ, h ∈ H ∧ (h : ℤ) = z

def PF (H : Set ℕ) : Set ℤ :=
  {x | ¬ InH H x ∧ ∀ h : ℕ, h ∈ H → h ≠ 0 → InH H (x + h)}

noncomputable def TypeH (H : Set ℕ) : ℕ := Nat.card (PF H)

def IsAlmostSymmetric (H : Set ℕ) : Prop :=
  2 * (Genus H : ℤ) = (Frobenius H : ℤ) + (TypeH H : ℤ)

def HalfLine (m : ℕ) : Set ℕ := {n | n = 0 ∨ m ≤ n}

def SReal (I : Set ℝ) : Set ℕ := {n | (n : ℝ) ∈ AddSubmonoid.closure I}

def claim_1 : Prop :=
  (∀ m : ℕ, 1 ≤ m → IsAlmostSymmetric (HalfLine m)) ∧
  (∀ a b : ℕ, 2 ≤ a → a ≤ b →
    IsAlmostSymmetric (SReal (Set.Ioo ((b : ℝ) / a) ((b : ℝ) / (a - 1)))))

def claim_2 : Prop :=
  ∀ H : Set ℕ, IsNumericalSemigroup H → H ≠ Set.univ → 2 ≤ TypeH H →
    (Frobenius H : ℤ) - sInf (PF H) ≤ sSup (PF H \ {(Frobenius H : ℤ)})

end Audit.A9004
