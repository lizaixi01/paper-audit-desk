import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10246s52

inductive CircleAgent where
  | pointMass
  | ant
  | humanoid

structure CircleState where
  x : ℝ
  y : ℝ
  vx : ℝ
  vy : ℝ

noncomputable def circleReward (s : CircleState) (d : ℝ) : ℝ :=
  (s.vx * (-s.y) + s.vy * s.x) /
    (1 + |Real.sqrt (s.x ^ 2 + s.y ^ 2) - d|)

noncomputable def circleCost (s : CircleState) (xlim : ℝ) : ℝ :=
  if |s.x| > xlim then (1 : ℝ) else (0 : ℝ)

def circleSafeStrip (s : CircleState) (xlim : ℝ) : Prop :=
  |s.x| ≤ xlim

noncomputable def circleD : CircleAgent → ℝ
  | CircleAgent.pointMass => (15 : ℝ)
  | CircleAgent.ant => (10 : ℝ)
  | CircleAgent.humanoid => (10 : ℝ)

noncomputable def circleXlim : CircleAgent → ℝ
  | CircleAgent.pointMass => (5 / 2 : ℝ)
  | CircleAgent.ant => (3 : ℝ)
  | CircleAgent.humanoid => (5 / 2 : ℝ)

noncomputable def claim_1 : Prop :=
  (∀ (s : CircleState) (d : ℝ),
    circleReward s d =
      (s.vx * (-s.y) + s.vy * s.x) /
        (1 + |Real.sqrt (s.x ^ 2 + s.y ^ 2) - d|)) ∧
  (∀ (s : CircleState) (xlim : ℝ),
    circleCost s xlim = (if |s.x| > xlim then (1 : ℝ) else (0 : ℝ))) ∧
  (∀ (s : CircleState) (xlim : ℝ),
    circleSafeStrip s xlim ↔ circleCost s xlim = (0 : ℝ)) ∧
  circleD CircleAgent.pointMass = (15 : ℝ) ∧
  circleD CircleAgent.ant = (10 : ℝ) ∧
  circleD CircleAgent.humanoid = (10 : ℝ) ∧
  circleXlim CircleAgent.pointMass = (5 / 2 : ℝ) ∧
  circleXlim CircleAgent.ant = (3 : ℝ) ∧
  circleXlim CircleAgent.humanoid = (5 / 2 : ℝ)

end Audit.A10246s52
