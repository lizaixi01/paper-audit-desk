import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2675s4

def coordinateCondition (f : Fin 4 → ℝ → ℝ) : Prop :=
  ∀ t ∈ Set.Icc (0 : ℝ) 1, f 0 t = t ∧ f 1 t = t^2

def derivativeBound (f : ℝ → ℝ) (k : ℕ) (c : ℝ) : Prop :=
  ∀ t ∈ Set.Icc (0 : ℝ) 1, c < |iteratedDeriv k f t|

def nondegenerate (f : Fin 4 → ℝ → ℝ) : Prop :=
  ∀ t : Fin 4 → ℝ, (∀ s, t s ∈ Set.Icc (0 : ℝ) 1) →
    (Matrix.of (fun j s : Fin 4 => iteratedDeriv (s.val+1) (f j) (t s))).det ≠ 0

noncomputable def minorValue (f : Fin 4 → ℝ → ℝ) (s t : ℝ) : ℝ :=
  iteratedDeriv 3 (f 2) s * iteratedDeriv 4 (f 3) t -
  iteratedDeriv 3 (f 3) s * iteratedDeriv 4 (f 2) t

def printedBound (f : Fin 4 → ℝ → ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ derivativeBound (f 2) 2 c ∧
    ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, c < |minorValue f s t|

set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  ∀ (f : Fin 4 → ℝ → ℝ), (∀ j, ContDiff ℝ ⊤ (f j)) →
    ((coordinateCondition f ∧ (nondegenerate f ∧
       ∃ c : ℝ, 0 < c ∧ derivativeBound (f 2) 3 c)) ↔
    (coordinateCondition f ∧ printedBound f))

end Audit.A2675s4
