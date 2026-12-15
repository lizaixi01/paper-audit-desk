import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2745s3

abbrev Point2 := Fin 2 → ℝ
def IsLine (L : AffineSubspace ℝ Point2) : Prop :=
  Module.finrank ℝ L.direction = 1
def CollinearSet (P : Finset Point2) : Prop :=
  ∃ L : AffineSubspace ℝ Point2, IsLine L ∧ ∀ p ∈ P, p ∈ L
def DeterminedLine (P : Finset Point2) (L : AffineSubspace ℝ Point2) : Prop :=
  IsLine L ∧ ∃ p ∈ P, ∃ q ∈ P, p ≠ q ∧ p ∈ L ∧ q ∈ L
noncomputable def IncidentNumber (P : Finset Point2) (p : Point2) : ℕ :=
  { L : AffineSubspace ℝ Point2 | DeterminedLine P L ∧ p ∈ L }.ncard
def claim_1 : Prop :=
  ∀ n : ℕ, ∀ P : Finset Point2, P.card = n → ¬ CollinearSet P →
    ∃ p ∈ P, (n : ℝ) / 26 + 2 ≤ (IncidentNumber P p : ℝ)

end Audit.A2745s3
