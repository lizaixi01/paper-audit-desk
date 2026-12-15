import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2945s5

open MeasureTheory Set

noncomputable def Ip (p u : ℝ) : ℝ :=
  (1 / 2 : ℝ) * u * Real.log (u / p) + (1 / 2 : ℝ) * (1 - u) * Real.log ((1 - u) / (1 - p))

def graphon (f : ℝ → ℝ → ℝ) : Prop :=
  Measurable (Function.uncurry f) ∧
  (∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
    f x y ∈ Set.Icc (0 : ℝ) 1 ∧ f x y = f y x)

noncomputable def I (p : ℝ) (f : ℝ → ℝ → ℝ) : ℝ :=
  ∫ x in Set.Icc (0 : ℝ) 1, ∫ y in Set.Icc (0 : ℝ) 1, Ip p (f x y)

noncomputable def T (f : ℝ → ℝ → ℝ) : ℝ :=
  (1 / 6 : ℝ) * ∫ x in Set.Icc (0 : ℝ) 1, ∫ y in Set.Icc (0 : ℝ) 1,
    ∫ z in Set.Icc (0 : ℝ) 1, f x y * f y z * f z x

noncomputable def phi (p t : ℝ) : ℝ :=
  sInf {r : ℝ | ∃ f : ℝ → ℝ → ℝ, graphon f ∧ T f ≥ t ∧ I p f = r}

noncomputable def cfun (t : ℝ) : ℝ → ℝ → ℝ :=
  fun _ _ => (6 * t) ^ ((1 : ℝ) / 3)

def optimized (p t : ℝ) (f : ℝ → ℝ → ℝ) : Prop :=
  graphon f ∧ T f ≥ t ∧ I p f = phi p t

def Nonconst (f : ℝ → ℝ → ℝ) : Prop :=
  ¬ ∃ d : ℝ, ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, f x y = d

def claim_1 : Prop :=
  ∃ p₀ : ℝ, p₀ > 0 ∧ ∀ p : ℝ, 0 < p → p ≤ p₀ →
    ∃ t' t'' : ℝ,
      p ^ 3 / 6 < t' ∧ t' < t'' ∧ t'' < 1 / 6 ∧
      (∀ t : ℝ, (p ^ 3 / 6 < t ∧ t < t') ∨ (t'' < t ∧ t < 1 / 6) →
        optimized p t (cfun t)) ∧
      ∃ S : Set ℝ,
        S.Nonempty ∧ S ⊆ Set.Ioo t' t'' ∧
        ∀ t ∈ S, ∀ f : ℝ → ℝ → ℝ, optimized p t f → Nonconst f

end Audit.A2945s5
