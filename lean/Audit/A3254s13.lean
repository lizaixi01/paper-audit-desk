import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3254s13

/-- Number of incidences between the Cartesian product A × B and the set L of
non-vertical lines, where a line is encoded by its coefficient pair (c, d),
representing the line y = c*x + d. -/
def incid (F : Type) [Field F] [DecidableEq F]
    (A B : Finset F) (L : Finset (F × F)) : ℕ :=
  ((((A ×ˢ B) ×ˢ L)).filter
    (fun q : (F × F) × (F × F) => q.1.2 = q.2.1 * q.1.1 + q.2.2)).card

/-- The energy set E of solutions to xs + t = x's' + t' with
(x, (s, t)) and (x', (s', t')) in A × L* (lines being encoded by (s, t)). -/
def energy (F : Type) [Field F] [DecidableEq F]
    (A : Finset F) (L : Finset (F × F)) : ℕ :=
  (((A ×ˢ L) ×ˢ (A ×ˢ L)).filter
    (fun q : (F × (F × F)) × (F × (F × F)) =>
      q.1.1 * q.1.2.1 + q.1.2.2 = q.2.1 * q.2.2.1 + q.2.2.2)).card

def claim_1 : Prop :=
  ∀ (F : Type) [Field F] [DecidableEq F]
    (A B : Finset F) (L : Finset (F × F)),
    A.card ≤ B.card →
    A.card * B.card ^ 2 ≤ L.card ^ 3 →
    (∀ p : ℕ, CharP F p → p = 0 ∨ A.card * L.card ≤ p ^ 2) →
    (incid F A B L : ℝ) =
      Real.sqrt (B.card : ℝ) * Real.sqrt (energy F A L : ℝ)

end Audit.A3254s13
