import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith

set_option autoImplicit false

namespace Audit.A1859

noncomputable def threshold (lower eta gamma lam prediction : ℝ) : ℝ :=
  if prediction < lower*eta then lower*eta
  else if prediction < lower*gamma then lam*lower*gamma+(1-lam)*prediction/eta
  else lower*gamma

noncomputable def qualifiesAt (trigger price : ℝ) : Bool :=
  decide (trigger ≤ price)

noncomputable def proceeds (trigger : ℝ) (prices : List ℝ) : ℝ :=
  (prices.find? (qualifiesAt trigger)).getD (prices.getLastD 0)

def peak (actual : ℝ) (prices : List ℝ) : Prop :=
  actual ∈ prices ∧ ∀ v ∈ prices, v ≤ actual

def claim_1 : Prop :=
  ∀ (lower upper eta gamma lam prediction actual : ℝ) (prices : List ℝ),
    0 < lower → 1 ≤ eta → eta ≤ gamma → 0 ≤ lam → lam ≤ 1 →
    eta = lam*gamma+1-lam → upper = lower*eta*gamma →
    lower ≤ prediction → prediction ≤ upper →
    peak actual prices → (∀ v ∈ prices, lower ≤ v ∧ v ≤ upper) →
    let revenue := proceeds (threshold lower eta gamma lam prediction) prices
    actual ≤ gamma*revenue ∧ (actual = prediction → actual ≤ eta*revenue)

def claim_2 : Prop :=
  ∀ lam : ℝ, 0 ≤ lam → lam ≤ 1 → 2*lam ≠ 0

def claim_3 : Prop :=
  ∀ (theta gamma eta : ℝ), 1 ≤ theta → 0 < gamma →
    eta = theta/gamma → eta = 0*gamma+1-0 → eta = 1 ∧ gamma = theta

end Audit.A1859
