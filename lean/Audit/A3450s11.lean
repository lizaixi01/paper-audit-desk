import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3450s11

noncomputable def avgFinite {X : Type} [Fintype X] (f : X → ℝ) : ℝ :=
  (∑ x : X, f x) / (Fintype.card X : ℝ)

noncomputable def l1Norm {X : Type} [Fintype X] (f : X → ℝ) : ℝ :=
  avgFinite (fun x : X => |f x|)

noncomputable def tupleProduct {X : Type} {k : ℕ} (g : X → ℝ) (s : Fin k → X) : ℝ :=
  ∏ i : Fin k, g (s i)

def isHomogeneous {X : Type} [DecidableEq X] {k : ℕ}
    (S : Finset (Fin k → X)) : Prop :=
  ∀ (j : Fin k) (x y : X),
    (S.filter (fun s => s j = x)).card = (S.filter (fun s => s j = y)).card

noncomputable def avgOverTuples {X : Type} {k : ℕ}
    (S : Finset (Fin k → X)) (F : (Fin k → X) → ℝ) : ℝ :=
  (∑ s ∈ S, F s) / (S.card : ℝ)

def claim_1 : Prop :=
  ∀ (k : ℕ) (ρ β ε : ℝ),
    0 < ρ → 0 < β → 0 < ε →
      ∃ N : ℕ,
        ∀ (X : Type) [Fintype X] [DecidableEq X],
          N ≤ Fintype.card X →
            ∀ (S : Finset (Fin k → X)),
              (∀ s ∈ S, Function.Injective s) →
                isHomogeneous S →
                  S.Nonempty →
                    (∀ (B : Finset X),
                      ρ * (Fintype.card X : ℝ) ≤ (B.card : ℝ) →
                        β * (S.card : ℝ) ≤
                          ((S.filter (fun s => ∀ i : Fin k, s i ∈ B)).card : ℝ)) →
                      ∀ (g : X → ℝ),
                        (∀ x : X, 0 ≤ g x ∧ g x ≤ 1) →
                          ρ + ε ≤ l1Norm g →
                            β - ε ≤ avgOverTuples S (tupleProduct g)

end Audit.A3450s11
