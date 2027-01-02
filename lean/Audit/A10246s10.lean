import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10246s10

open Classical in
noncomputable def projSet (x : ℝ) (S : Set ℝ) : ℝ :=
  if h : ∃ y ∈ closure S, ∀ z ∈ closure S, |y - x| ≤ |z - x|
  then Classical.choose h
  else 0

noncomputable def lqclpFa (q r s c delta lam : ℝ) : EReal :=
  if lam = 0 then
    let coeff := r ^ 2 / s - q
    if coeff < 0 then ⊥
    else if coeff > 0 then ⊤
    else ((-(r * c / s) : ℝ) : EReal)
  else
    (((1 / (2 * lam)) * (r ^ 2 / s - q) + (lam / 2) * (c ^ 2 / s - delta) - r * c / s : ℝ) : EReal)

noncomputable def lqclpFb (q delta lam : ℝ) : EReal :=
  if lam = 0 then
    if q > 0 then ⊥
    else if q < 0 then ⊤
    else (0 : EReal)
  else
    ((-(1 / 2 : ℝ) * (q / lam + lam * delta) : ℝ) : EReal)

noncomputable def lqclpDualObj (q r s c delta lam : ℝ) : EReal :=
  if lam * c - r > 0 then lqclpFa q r s c delta lam else lqclpFb q delta lam

def claim_1 : Prop :=
  ∀ (n : ℕ) (g b : Fin n → ℝ) (c delta : ℝ) (H : Matrix (Fin n) (Fin n) ℝ),
    0 < delta →
    H.PosDef →
    (∃ x₀ : Fin n → ℝ, dotProduct b x₀ + c < 0 ∧ dotProduct x₀ (H.mulVec x₀) < delta) →
    let feas : Set (Fin n → ℝ) := {x | dotProduct b x + c ≤ 0 ∧ dotProduct x (H.mulVec x) ≤ delta}
    ∀ xStar : Fin n → ℝ, xStar ∈ feas → (∀ x ∈ feas, dotProduct g xStar ≤ dotProduct g x) →
      let q := dotProduct g (H⁻¹.mulVec g)
      let r := dotProduct g (H⁻¹.mulVec b)
      let s := dotProduct b (H⁻¹.mulVec b)
      let LambdaA : Set ℝ := {lam | lam * c - r > 0 ∧ 0 ≤ lam}
      let LambdaB : Set ℝ := {lam | lam * c - r ≤ 0 ∧ 0 ≤ lam}
      let lamAStar := projSet (Real.sqrt ((q - r ^ 2 / s) / (delta - c ^ 2 / s))) LambdaA
      let lamBStar := projSet (Real.sqrt (q / delta)) LambdaB
      ∃ lamStar : ℝ, 0 ≤ lamStar ∧
        IsMaxOn (lqclpDualObj q r s c delta) {lam : ℝ | 0 ≤ lam} lamStar ∧
        let nuStar := max ((lamStar * c - r) / s) 0
        xStar = -(1 / lamStar) • (H⁻¹.mulVec (g + nuStar • b)) ∧
        (lamStar = lamAStar ∨ lamStar = lamBStar) ∧
        lamStar = (if lqclpFa q r s c delta lamAStar > lqclpFb q delta lamBStar
                   then lamAStar else lamBStar)

end Audit.A10246s10
