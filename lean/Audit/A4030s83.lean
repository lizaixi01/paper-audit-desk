import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4030s83

private noncomputable def isRSDeepHole {F : Type} [Field F] [DecidableEq F]
    (D : Finset F) (k : ℕ) (u : F → F) : Prop :=
  ∀ f : Polynomial F, f.natDegree < k →
    D.card - k ≤ (D.filter (fun x => f.eval x ≠ u x)).card

private noncomputable def hasInterpDegree {F : Type} [Field F]
    (D : Finset F) (k : ℕ) (u : F → F) : Prop :=
  ∃ f : Polynomial F, f.natDegree = k ∧ ∀ x ∈ D, f.eval x = u x

def claim_1 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : ℕ),
    let D : Finset (ZMod p) := Finset.univ.erase 0
    1 ≤ k →
    k < D.card →
    ∀ u : ZMod p → ZMod p,
      isRSDeepHole D k u ↔ hasInterpDegree D k u

end Audit.A4030s83
