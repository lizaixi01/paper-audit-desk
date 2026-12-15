import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3024s8

noncomputable def planeDist (x y : ℝ × ℝ) : ℝ :=
  Real.sqrt ((x.1 - y.1) ^ 2 + (x.2 - y.2) ^ 2)

noncomputable def vecV : Set (ℝ × ℝ) :=
  {v | ∃ i : ℤ, ∃ j : ℤ,
      0 ≤ i ∧ i ≤ 5 ∧ -2 ≤ j ∧ j ≤ 2 ∧
      v = (Real.cos (i * Real.arcsin (Real.sqrt 3 / 2) +
                     j * Real.arcsin (1 / Real.sqrt 12)),
           Real.sin (i * Real.arcsin (Real.sqrt 3 / 2) +
                     j * Real.arcsin (1 / Real.sqrt 12)))}

noncomputable def W : Set (ℝ × ℝ) :=
  {p | planeDist p (0, 0) ≤ Real.sqrt 3 ∧
       ∃ v ∈ vecV, ∃ w ∈ vecV, p = v + w}

noncomputable def hexVertex (k : ℤ) : ℝ × ℝ :=
  (Real.cos (k * Real.pi / 3), Real.sin (k * Real.pi / 3))

noncomputable def H : Set (ℝ × ℝ) :=
  {(0, 0)} ∪ {p | ∃ k : ℤ, 0 ≤ k ∧ k ≤ 5 ∧ p = hexVertex k}

noncomputable def graphM : Set (ℝ × ℝ) :=
  W ∪ ⋃ k : ℤ, ⋃ _h : 0 ≤ k ∧ k ≤ 5, (fun p => p + hexVertex k) '' W

def HasMonoTripleInH (c : ℝ × ℝ → Fin 4) : Prop :=
  ∃ a ∈ H, ∃ b ∈ H, ∃ z ∈ H,
    a ≠ b ∧ a ≠ z ∧ b ≠ z ∧ c a = c b ∧ c b = c z

def IsUnitDist4ColoringOfM (c : ℝ × ℝ → Fin 4) : Prop :=
  ∀ x ∈ graphM, ∀ y ∈ graphM, planeDist x y = 1 → c x ≠ c y

def claim_1 : Prop :=
  ¬ ∃ c : ℝ × ℝ → Fin 4,
    IsUnitDist4ColoringOfM c ∧ HasMonoTripleInH c

end Audit.A3024s8
