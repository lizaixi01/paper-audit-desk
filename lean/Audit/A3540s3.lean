import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3540s3

def dotp {d : ℕ} (x y : Fin d → ℝ) : ℝ := ∑ i, x i * y i

noncomputable def zstar {d : ℕ} (S : Set (Fin d → ℝ)) (c : Fin d → ℝ) : ℝ :=
  sInf (dotp c '' S)

def WstarSet {d : ℕ} (S : Set (Fin d → ℝ)) (c : Fin d → ℝ) : Set (Fin d → ℝ) :=
  {w | w ∈ S ∧ ∀ v ∈ S, dotp c w ≤ dotp c v}

noncomputable def spoLoss {d : ℕ} (S : Set (Fin d → ℝ)) (ĉ c : Fin d → ℝ) : ℝ :=
  sSup (dotp c '' WstarSet S ĉ) - zstar S c

noncomputable def spoPlusLoss {d : ℕ} (S : Set (Fin d → ℝ))
    (wstar : (Fin d → ℝ) → (Fin d → ℝ)) (ĉ c : Fin d → ℝ) : ℝ :=
  sSup ((fun w => dotp c w - 2 * dotp ĉ w) '' S) + 2 * dotp ĉ (wstar c) - zstar S c

def claim_1 : Prop :=
  ∀ (d : ℕ) (S : Set (Fin d → ℝ)) (wstar : (Fin d → ℝ) → (Fin d → ℝ)),
    S.Nonempty → IsCompact S → Convex ℝ S →
    (∀ c : Fin d → ℝ, wstar c ∈ WstarSet S c) →
    ∀ c : Fin d → ℝ,
      (∀ ĉ : Fin d → ℝ, spoLoss S ĉ c ≤ spoPlusLoss S wstar ĉ c) ∧
      ConvexOn ℝ Set.univ (fun ĉ => spoPlusLoss S wstar ĉ c) ∧
      (∀ ĉ ĉ' : Fin d → ℝ,
        spoPlusLoss S wstar ĉ c
          + dotp (2 • (wstar c - wstar ((2 : ℝ) • ĉ - c))) (ĉ' - ĉ)
        ≤ spoPlusLoss S wstar ĉ' c)

end Audit.A3540s3
