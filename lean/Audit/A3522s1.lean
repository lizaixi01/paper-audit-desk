import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3522s1

def claimDot {d : ℕ} (x y : Fin d → ℝ) : ℝ :=
  ∑ i : Fin d, x i * y i

def claimEquiangular (alpha : ℝ) {d : ℕ} (S : Finset (Fin d → ℝ)) : Prop :=
  (∀ x ∈ S, claimDot x x = 1) ∧
  (∀ x ∈ S, ∀ y ∈ S, x ≠ y → claimDot x y = alpha ∨ claimDot x y = -alpha)

noncomputable def claimNAlpha (alpha : ℝ) (d : ℕ) : ℕ :=
  (Int.floor
    (sSup { r : ℝ | ∃ S : Finset (Fin d → ℝ),
      claimEquiangular alpha S ∧ r = (S.card : ℝ) })).toNat

noncomputable def claimAdjMul {k : ℕ} (G : SimpleGraph (Fin k))
    (v : Fin k → ℝ) : Fin k → ℝ :=
  fun i => ∑ j : Fin k,
    @ite ℝ (G.Adj i j) (Classical.propDecidable (G.Adj i j)) (v j) 0

def claimAdjEigenvector {k : ℕ} (G : SimpleGraph (Fin k))
    (mu : ℝ) (v : Fin k → ℝ) : Prop :=
  v ≠ 0 ∧ claimAdjMul G v = mu • v

def claimGraphSpectralRadius {k : ℕ} (G : SimpleGraph (Fin k)) (r : ℝ) : Prop :=
  (∃ v : Fin k → ℝ, claimAdjEigenvector G r v) ∧
  ∀ (mu : ℝ) (v : Fin k → ℝ), claimAdjEigenvector G mu v → |mu| ≤ r

noncomputable def claimSpectralRadiusOrder (r : ℝ) : WithTop ℕ :=
  sInf { k : WithTop ℕ | ∃ n : ℕ, k = (n : WithTop ℕ) ∧
    ∃ G : SimpleGraph (Fin n), claimGraphSpectralRadius G r }

def claim_1 : Prop :=
  ∀ (alpha : ℝ), 0 < alpha → alpha < 1 →
    (let lambda : ℝ := (1 - alpha) / (2 * alpha)
     let k : WithTop ℕ := claimSpectralRadiusOrder lambda
     (k < ⊤ → ∃ n : ℕ, k = (n : WithTop ℕ) ∧
       ∃ d0 : ℕ, ∀ d : ℕ, d0 < d →
         (claimNAlpha alpha d : ℤ) =
           Int.floor (((n : ℝ) * ((d : ℝ) - 1)) / ((n : ℝ) - 1))) ∧
     (k = ⊤ →
       (fun d : ℕ => (claimNAlpha alpha d : ℝ) - (d : ℝ)) =o[Filter.atTop]
         (fun d : ℕ => (d : ℝ))))

end Audit.A3522s1
