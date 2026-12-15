import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3637s83

structure PseudoSpace : Type 1 where
  α : Type
  h : PseudoMetricSpace α

noncomputable def psDist (X : PseudoSpace) (x y : X.α) : ℝ := @dist X.α X.h.toDist x y

abbrev MetricFamily := ℕ → PseudoSpace

noncomputable def IsBoundedFamily (𝕏 : MetricFamily) : Prop :=
  ∃ D : ℝ, ∀ n : ℕ, ∀ x y : (𝕏 n).α, psDist (𝕏 n) x y ≤ D

noncomputable def RDecompOver (𝕏 : MetricFamily) (r : ℝ) (𝕐 : MetricFamily) : Prop :=
  ∀ n : ℕ, ∃ (A : Fin 2 → Set (𝕏 n).α) (P : Fin 2 → ℕ → Set (𝕏 n).α),
    A 0 ∪ A 1 = Set.univ ∧
    (∀ i : Fin 2, A i = ⋃ j : ℕ, P i j) ∧
    (∀ (i : Fin 2) (j j' : ℕ), j ≠ j' → ∀ x ∈ P i j, ∀ y ∈ P i j',
        r ≤ psDist (𝕏 n) x y) ∧
    (∀ (i : Fin 2) (j : ℕ), ∃ k : ℕ, ∃ f : (𝕐 k).α → (𝕏 n).α,
        (∀ x : (𝕐 k).α, f x ∈ P i j) ∧
        (∀ y ∈ P i j, ∃ x : (𝕐 k).α, f x = y) ∧
        (∀ x y : (𝕐 k).α, psDist (𝕐 k) x y = psDist (𝕏 n) (f x) (f y)))

inductive HasFDC : MetricFamily → Prop
  | bounded {𝕏 : MetricFamily} (hb : IsBoundedFamily 𝕏) : HasFDC 𝕏
  | decomp {𝕏 : MetricFamily} (𝕐 : ℝ → MetricFamily)
      (hY : ∀ r : ℝ, HasFDC (𝕐 r))
      (hd : ∀ r : ℝ, 0 < r → RDecompOver 𝕏 r (𝕐 r)) :
      HasFDC 𝕏

noncomputable def GromovProduct (X : PseudoSpace) (x₀ x y : X.α) : ℝ :=
  (1 / 2 : ℝ) * (psDist X x x₀ + psDist X y x₀ - psDist X x y)

def GromovZeroHyperbolic (X : PseudoSpace) : Prop :=
  ∃ x₀ : X.α, ∀ x y z : X.α,
    GromovProduct X x₀ x z ≥ min (GromovProduct X x₀ x y) (GromovProduct X x₀ y z)

noncomputable def single (X : PseudoSpace) : MetricFamily := fun _ => X

def claim_1 : Prop :=
  ∀ X : PseudoSpace, GromovZeroHyperbolic X → HasFDC (single X)

end Audit.A3637s83
