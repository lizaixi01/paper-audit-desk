import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3728s30

abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)

noncomputable def globalObj {ι : Type} [Fintype ι] {d : ℕ}
    (p : ι → ℝ) (F : ι → Euc d → ℝ) (x : Euc d) : ℝ :=
  ∑ k, p k * F k x

noncomputable def meanVec {ι : Type} [Fintype ι] {d : ℕ}
    (p : ι → ℝ) (wk : ι → Euc d) : Euc d :=
  ∑ k, p k • wk k

noncomputable def SmoothL {d : ℕ} (L : ℝ) (F : Euc d → ℝ) : Prop :=
  Differentiable ℝ F ∧
    ∀ x y : Euc d, ‖gradient F x - gradient F y‖ ≤ L * ‖x - y‖

noncomputable def HessianLower {d : ℕ} (Lminus : ℝ) (F : Euc d → ℝ) : Prop :=
  Differentiable ℝ (fun y : Euc d => gradient F y) ∧
    ∀ (x v : Euc d),
      -Lminus * ‖v‖ ^ 2 ≤
        inner ℝ ((fderiv ℝ (fun y : Euc d => gradient F y) x) v) v

noncomputable def Dissimilar {ι : Type} [Fintype ι] {d : ℕ}
    (p : ι → ℝ) (F : ι → Euc d → ℝ) (B : ℝ) (w : Euc d) : Prop :=
  (∑ k : ι, p k * ‖gradient (F k) w‖ ^ 2) ≤
    B ^ 2 * ‖gradient (globalObj p F) w‖ ^ 2

noncomputable def BoundedDissim {ι : Type} [Fintype ι] {d : ℕ}
    (p : ι → ℝ) (F : ι → Euc d → ℝ) (ε Bε : ℝ) : Prop :=
  0 < ε ∧ 0 < Bε ∧
    ∀ w : Euc d,
      ε < ‖gradient (globalObj p F) w‖ ^ 2 → Dissimilar p F Bε w

noncomputable def Inexact {d : ℕ} (F : Euc d → ℝ) (μ γ : ℝ)
    (w wk : Euc d) : Prop :=
  ‖gradient F wk + μ • (wk - w)‖ ≤ γ * ‖gradient F w‖

noncomputable def localErr {d : ℕ} (F : Euc d → ℝ) (μ : ℝ)
    (w wk : Euc d) : Euc d :=
  gradient F wk + μ • (wk - w)

noncomputable def Mvec {ι : Type} [Fintype ι] {d : ℕ}
    (p : ι → ℝ) (F : ι → Euc d → ℝ) (μ : ℝ)
    (w : Euc d) (wk : ι → Euc d) : Euc d :=
  ∑ k, p k •
    (gradient (F k) (wk k) - gradient (F k) w -
      localErr (F k) μ w (wk k))

def claim_1 : Prop :=
  ∀ (d : ℕ) (ι : Type) [Fintype ι]
    (p : ι → ℝ) (F : ι → Euc d → ℝ)
    (L Lminus μ γ B ε Bε : ℝ) (w : Euc d) (wk : ι → Euc d),
    (∀ k : ι, 0 ≤ p k) →
    ((∑ k : ι, p k) = 1) →
    0 ≤ L →
    (∀ k : ι, SmoothL L (F k)) →
    SmoothL L (globalObj p F) →
    0 < Lminus →
    (∀ k : ι, HessianLower Lminus (F k)) →
    0 < μ - Lminus →
    0 ≤ γ →
    γ ≤ 1 →
    1 ≤ B →
    gradient (globalObj p F) w ≠ 0 →
    Dissimilar p F B w →
    BoundedDissim p F ε Bε →
    (∀ k : ι, Inexact (F k) μ γ w (wk k)) →
    let f : Euc d → ℝ := globalObj p F
    let barw : Euc d := meanVec p wk
    let barMu : ℝ := μ - Lminus
    let g : Euc d := gradient f w
    let Mv : Euc d := Mvec p F μ w wk
    (f barw ≤
      f w + inner ℝ g (barw - w) + (L / 2) * ‖barw - w‖ ^ 2) ∧
    (f w + inner ℝ g (barw - w) + (L / 2) * ‖barw - w‖ ^ 2 ≤
      f w - (1 / μ) * ‖g‖ ^ 2 - (1 / μ) * inner ℝ g Mv +
        (L * (1 + γ) ^ 2 * B ^ 2 / (2 * barMu ^ 2)) * ‖g‖ ^ 2) ∧
    (f w - (1 / μ) * ‖g‖ ^ 2 - (1 / μ) * inner ℝ g Mv +
        (L * (1 + γ) ^ 2 * B ^ 2 / (2 * barMu ^ 2)) * ‖g‖ ^ 2 ≤
      f w -
        ((1 - γ * B) / μ -
          L * B * (1 + γ) / (barMu * μ) -
          L * (1 + γ) ^ 2 * B ^ 2 / (2 * barMu ^ 2)) * ‖g‖ ^ 2)

end Audit.A3728s30
