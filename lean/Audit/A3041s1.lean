import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3041s1

def reducedToIdentity {k : ℕ} (w : List (Fin k ⊕ Fin k)) : Prop :=
  (w.map (fun x => Sum.elim (FreeGroup.of (α := Fin k))
    (fun y => (FreeGroup.of y)⁻¹) x)).prod = 1

noncomputable def zeroRankWordCount (k t : ℕ) : ℕ :=
  Nat.card {w : Fin t → (Fin k ⊕ Fin k) // reducedToIdentity (List.ofFn w)}

noncomputable def zeroRankGrowth (k : ℕ) : ℝ :=
  Filter.limsup (fun t : ℕ => (zeroRankWordCount k t : ℝ) ^ (1 / (t : ℝ)))
    Filter.atTop

def claim_1 : Prop :=
  ∀ k : ℕ, 2 ≤ k →
    zeroRankGrowth k =
      Filter.limsup
        (fun t : ℕ =>
          (Nat.card {w : Fin t → (Fin k ⊕ Fin k) //
            reducedToIdentity (List.ofFn w)} : ℝ) ^ (1 / (t : ℝ)))
        Filter.atTop ∧
    zeroRankGrowth k = 2 * Real.sqrt (2 * (k : ℝ) - 1)

end Audit.A3041s1
