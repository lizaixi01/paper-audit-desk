import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3562s3

open scoped Classical in
noncomputable def muDef (ε₀ : ℝ) : ℝ := 1 / 4 - ε₀ / 100

open scoped Classical in
noncomputable def etaWeight (μ : ℝ) (y : ZMod 2) : ℝ :=
  if y = 0 then 1 - μ else μ / 2

open scoped Classical in
noncomputable def yWeight (n : ℕ) (μ : ℝ) (y : Fin n → ZMod 2) : ℝ :=
  ∏ i : Fin n, etaWeight μ (y i)

open scoped Classical in
noncomputable def cube (n : ℕ) : Set (Fin n → ZMod 2) :=
  {x | ∀ i, x i = 1 ∨ x i = -1}

open scoped Classical in
noncomputable def probX (n : ℕ) (V : Submodule (ZMod 2) (Fin n → ZMod 2)) : ℝ :=
  ((V.carrier ∩ cube n).ncard : ℝ) / (2 : ℝ) ^ n

open scoped Classical in
noncomputable def probY (n : ℕ) (μ : ℝ) (V : Submodule (ZMod 2) (Fin n → ZMod 2)) : ℝ :=
  ∑ y : Fin n → ZMod 2, if y ∈ V then yWeight n μ y else 0

open scoped Classical in
noncomputable def spanEvent (n : ℕ) (V : Submodule (ZMod 2) (Fin n → ZMod 2))
    (xs : Fin n → (Fin n → ZMod 2)) : Prop :=
  Submodule.span (ZMod 2) (Set.range xs) = V

open scoped Classical in
noncomputable def probA (n : ℕ) (V : Submodule (ZMod 2) (Fin n → ZMod 2)) : ℝ :=
  (({xs : Fin n → (Fin n → ZMod 2) | spanEvent n V xs}.ncard : ℝ) /
    (2 : ℝ) ^ (n * n))

open scoped Classical in
noncomputable def nontrivial (n : ℕ) (V : Submodule (ZMod 2) (Fin n → ZMod 2)) : Prop :=
  Submodule.span (ZMod 2) (V.carrier ∩ cube n) = V

open scoped Classical in
noncomputable def hyperplane (n : ℕ) (V : Submodule (ZMod 2) (Fin n → ZMod 2)) : Prop :=
  Module.finrank (ZMod 2) V = n - 1

open scoped Classical in
noncomputable def combinatorialDim (n : ℕ) (d : ℝ) : Prop :=
  (∃ k : ℤ, d = (k : ℝ) / (n : ℝ)) ∧ 1 ≤ d ∧ d ≤ (n : ℝ)

open scoped Classical in
noncomputable def grassmannian (n : ℕ) (d : ℝ) :
    Set (Submodule (ZMod 2) (Fin n → ZMod 2)) :=
  {V | nontrivial n V ∧ hyperplane n V ∧
    (2 : ℝ) ^ (d - 1 / (n : ℝ)) < ((V.carrier ∩ cube n).ncard : ℝ) ∧
    ((V.carrier ∩ cube n).ncard : ℝ) ≤ (2 : ℝ) ^ d}

open scoped Classical in
noncomputable def unexceptional (n : ℕ) (μ ε₁ : ℝ)
    (V : Submodule (ZMod 2) (Fin n → ZMod 2)) : Prop :=
  probX n V < ε₁ * probY n μ V

open scoped Classical in
noncomputable def unexSum (n : ℕ) (d μ ε₁ : ℝ) : ℝ :=
  ∑' V : Submodule (ZMod 2) (Fin n → ZMod 2),
    if V ∈ grassmannian n d ∧ unexceptional n μ ε₁ V then probA n V else 0

def claim_1 : Prop :=
  ∀ ε₀ ε₁ : ℝ, 0 < ε₀ → ε₀ < 1 → 0 < ε₁ → ε₁ < ε₀ →
  ∀ δ : ℝ, 0 < δ →
  ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
  ∀ d : ℝ, combinatorialDim n d →
  ((3 : ℝ) / 4 + 2 * ε₀) ^ (n : ℝ) < (2 : ℝ) ^ (d - (n : ℝ)) →
  (2 : ℝ) ^ (d - (n : ℝ)) < 100 / Real.sqrt (n : ℝ) →
  unexSum n d (muDef ε₀) ε₁ ≤
    (2 : ℝ) ^ (δ * (n : ℝ)) * (2 : ℝ) ^ (n : ℝ) *
      ε₁ ^ (ε₀ * (n : ℝ) / 100)

end Audit.A3562s3
