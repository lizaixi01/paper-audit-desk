import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3254s15

def IsLine {F : Type} [Field F] (S : Set (F × F)) : Prop :=
  ∃ a b c : F, (a ≠ 0 ∨ b ≠ 0) ∧ S = {p | a * p.1 + b * p.2 = c}

def IsVerticalLine {F : Type} [Field F] (S : Set (F × F)) : Prop :=
  ∃ x : F, S = {p | p.1 = x}

noncomputable def IncidenceCount {F : Type} [Field F] (P : Finset (F × F)) (L : Finset (Set (F × F))) : ℕ :=
  Nat.card { ql : (F × F) × Set (F × F) // ql.1 ∈ P ∧ ql.2 ∈ L ∧ ql.1 ∈ ql.2 }

def claim_1 : Prop :=
  ∀ {F : Type} [Field F] (A B : Finset F) (L : Finset (Set (F × F))),
    (∀ ℓ ∈ L, IsLine ℓ) →
    (∀ ℓ ∈ L, ¬ IsVerticalLine ℓ) →
    IncidenceCount (A ×ˢ B) L ≤ A.card * L.card ∧
    (B.card ^ 2 > A.card * L.card →
      (IncidenceCount (A ×ˢ B) L : ℝ) ≤ (A.card * L.card : ℝ) ∧
      (A.card * L.card : ℝ) ≤ (A.card : ℝ) ^ ((3 : ℝ) / 4) * (B.card : ℝ) ^ ((1 : ℝ) / 2) * (L.card : ℝ) ^ ((3 : ℝ) / 4))

end Audit.A3254s15
