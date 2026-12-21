import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A9007

def faSigma {ι : Type} (t p : ι → ℝ) (j : ι) : ℝ := t j + p j
def faM {ι : Type} (t p : ι → ℝ) (j : ι) : ℝ := max (t j) (p j)
def faImbalanced {ι : Type} (μ : ℝ) (t p : ι → ℝ) (j : ι) : Prop := μ * min (t j) (p j) ≤ faM t p j
def faRed {ι : Type} (μ ν : ℝ) (t p : ι → ℝ) (j k : ι) : Prop := faImbalanced μ t p j ∧ t k ≤ faM t p j ∧ ν * faM t p j ≤ t k ∧ ν * t k ≤ p k
def faParam (μ ν : ℝ) : Prop := 1 < μ ∧ 0 < ν ∧ ν < 1 ∧ 1 / ν < μ ∧ 1 + 1 / μ ≤ ν + ν ^ 2
def faNonneg {ι : Type} (t p : ι → ℝ) : Prop := (∀ j, 0 ≤ t j) ∧ (∀ j, 0 ≤ p j)
def faGenPos {ι : Type} (t p : ι → ℝ) : Prop := (∀ j k, t j = t k → j = k) ∧ (∀ j k, p j = p k → j = k) ∧ (∀ j k, faSigma t p j = faSigma t p k → j = k) ∧ (∀ j k, t j ≠ p k) ∧ (∀ j k, t j ≠ faSigma t p k) ∧ (∀ j k, p j ≠ faSigma t p k)
abbrev faPrioOp := Bool × Bool × ℝ
noncomputable def faMerge : List faPrioOp → List faPrioOp → List faPrioOp
  | [], l => l
  | l, [] => l
  | a :: as, b :: bs => if a.2.2 ≤ b.2.2 then a :: faMerge as (b :: bs) else b :: faMerge (a :: as) bs
termination_by l₁ l₂ => l₁.length + l₂.length
decreasing_by
  simp_wf
  simp only [List.length_cons]
  omega
def faChain (tag : Bool) (β t p : ℝ) : List faPrioOp := [(tag, false, β * t), (tag, true, p)]
noncomputable def faPairOrder (β tj pj tk pk : ℝ) : List (Bool × Bool) := (faMerge (faChain false β tj pj) (faChain true β tk pk)).map (fun x => (x.1, x.2.1))
def faOpDur (tj pj tk pk : ℝ) : Bool × Bool → ℝ
  | (false, false) => tj
  | (false, true) => pj
  | (true, false) => tk
  | (true, true) => pk
def faSumBefore (order : List (Bool × Bool)) (target : Bool × Bool) (jobTag : Bool) (dur : Bool × Bool → ℝ) : ℝ := ((order.takeWhile (fun o => o ≠ target)).filter (fun o => o.1 = jobTag)).map dur |>.sum
noncomputable def faDelayOne {ι : Type} (t p : ι → ℝ) (j k : ι) : ℝ :=
  let order := faPairOrder 1 (t j) (p j) (t k) (p k)
  let dur := faOpDur (t j) (p j) (t k) (p k)
  faSumBefore order (true, true) false dur
noncomputable def faD {ι : Type} (t p : ι → ℝ) (j k : ι) : ℝ := faDelayOne t p j k + faDelayOne t p k j
def faDStar {ι : Type} (t p : ι → ℝ) (j k : ι) : ℝ := min (faSigma t p j) (faSigma t p k)
noncomputable def faRho {ι : Type} (t p : ι → ℝ) (j k : ι) : ℝ := faD t p j k / faDStar t p j k
structure faSplit where
  dsG : ℝ
  dsB : ℝ
  dG : ℝ
  dB : ℝ
noncomputable def faP {ι : Type} [Fintype ι] [DecidableEq ι] (μ ν : ℝ) (t p : ι → ℝ) (k : ι) : Finset ι := by
  classical
  exact Finset.univ.filter (fun r => t r < t k ∧ ∃ j, faRed μ ν t p j k ∧ faRed μ ν t p j r)
def faSpecialGreen {ι : Type} [Fintype ι] [DecidableEq ι] (μ ν : ℝ) (t p : ι → ℝ) (k r : ι) (s : faSplit) : Prop :=
  r ∈ faP μ ν t p k ∧
  (∃ s0 : ι, faRed μ ν t p s0 r ∧ faRed μ ν t p s0 k) ∧
  faImbalanced μ t p r ∧ faImbalanced μ t p k ∧
  (∃ x : ι, faRed μ ν t p r x ∧ faRed μ ν t p k x) ∧
  ν * t k ≤ t r ∧
  s.dsG + s.dsB = faDStar t p r k ∧
  s.dG + s.dB = faD t p r k ∧
  min (t r) (t k) ≤ s.dsG ∧ min (p r) (p k) ≤ s.dsB ∧
  s.dG * faDStar t p r k = s.dsG * faD t p r k ∧
  s.dB * faDStar t p r k = s.dsB * faD t p r k

def claim_1 : Prop :=
  ∀ {α : Type} [Fintype α] [DecidableEq α] (t p : α → ℝ),
    faNonneg t p → faGenPos t p → ∀ μ ν : ℝ, faParam μ ν →
    ∀ j k : α, j ≠ k → faSigma t p j < faSigma t p k →
      ¬ faRed μ ν t p j k → faRho t p j k ≤ max ((2 * μ + 1) / (μ + 1)) (1 + ν)

def claim_2 : Prop :=
  ∀ {α : Type} [Fintype α] [DecidableEq α] (t p : α → ℝ),
    faNonneg t p → faGenPos t p → ∀ μ ν : ℝ, faParam μ ν →
    ∀ k r : α, ∀ s : faSplit, faSpecialGreen μ ν t p k r s →
      ν * t k ≤ s.dsG ∧ s.dG / s.dsG ≤ 1 + 1 / (ν * (μ + 1))

end Audit.A9007
