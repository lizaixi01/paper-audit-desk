import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3804s7

noncomputable def subspaceDist (Fq : Type) [Field Fq] (W : Type) [AddCommGroup W]
    [Module Fq W] (A B : Submodule Fq W) : ℕ :=
  Module.finrank Fq (A ⊔ B : Submodule Fq W) - Module.finrank Fq (A ⊓ B : Submodule Fq W)

noncomputable def codeMinDist (Fq : Type) [Field Fq] (W : Type) [AddCommGroup W]
    [Module Fq W] (C : Set (Submodule Fq W)) : ℕ :=
  sInf {n : ℕ | ∃ X ∈ C, ∃ Y ∈ C, X ≠ Y ∧ n = subspaceDist Fq W X Y}

noncomputable def normalizedMinDist (Fq : Type) [Field Fq] (W : Type) [AddCommGroup W]
    [Module Fq W] (ℓ : ℕ) (C : Set (Submodule Fq W)) : ℝ :=
  (codeMinDist Fq W C : ℝ) / (2 * (ℓ : ℝ))

noncomputable def normalizedWeight (N ℓ : ℕ) : ℝ := (ℓ : ℝ) / (N : ℝ)

noncomputable def codeRate (Fq : Type) [Field Fq] [Fintype Fq] (W : Type) [AddCommGroup W]
    [Module Fq W] (N ℓ : ℕ) (C : Set (Submodule Fq W)) : ℝ :=
  Real.logb (Fintype.card Fq : ℝ) (Set.ncard C : ℝ) / ((N : ℝ) * (ℓ : ℝ))

def claim_1 : Prop :=
  ∀ (Fq : Type) [Field Fq] [Fintype Fq],
    ∃ o : ℕ → ℝ, Filter.Tendsto o Filter.atTop (nhds 0) ∧
      ∀ (N ℓ : ℕ), 0 < N → 0 < ℓ → ℓ ≤ N →
        ∀ (W : Type) [AddCommGroup W] [Module Fq W] [Fintype W],
          Module.finrank Fq W = N →
          ∀ C : Set (Submodule Fq W), C.Nonempty →
            (∀ V ∈ C, Module.finrank Fq V = ℓ) → 2 ≤ Set.ncard C →
            codeRate Fq W N ℓ C ≤
              (1 - normalizedMinDist Fq W ℓ C / 2) *
                (1 - normalizedWeight N ℓ * (1 + normalizedMinDist Fq W ℓ C / 2)) + o N ∧
            ∃ Cp : Set (Submodule Fq W), Cp.Nonempty ∧
              (∀ V ∈ Cp, Module.finrank Fq V = ℓ) ∧ 2 ≤ Set.ncard Cp ∧
              normalizedMinDist Fq W ℓ Cp = normalizedMinDist Fq W ℓ C ∧
              (1 - normalizedMinDist Fq W ℓ C) *
                (1 - normalizedWeight N ℓ * (normalizedMinDist Fq W ℓ C + 1)) + o N
                ≤ codeRate Fq W N ℓ Cp

end Audit.A3804s7
