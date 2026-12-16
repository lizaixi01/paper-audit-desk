import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3562s10

def CubeSet (F : Type) [Field F] (n : ℕ) : Set (Fin n → F) :=
  {x | ∀ i, x i = 1 ∨ x i = -1}

noncomputable def InterCard (F : Type) [Field F] [Fintype F] (n : ℕ)
    (V : Submodule F (Fin n → F)) : ℕ :=
  Nat.card ↥(CubeSet F n ∩ (V : Set (Fin n → F)))

def NonTrivial (F : Type) [Field F] (n : ℕ)
    (V : Submodule F (Fin n → F)) : Prop :=
  Submodule.span F (CubeSet F n ∩ (V : Set (Fin n → F))) = V

def IsGr (F : Type) [Field F] [Fintype F] (n : ℕ) (d : ℝ)
    (V : Submodule F (Fin n → F)) : Prop :=
  Module.finrank F V = n - 1 ∧ NonTrivial F n V ∧
    (2 : ℝ) ^ (d - 1 / (n : ℝ)) < (InterCard F n V : ℝ) ∧
    (InterCard F n V : ℝ) ≤ (2 : ℝ) ^ d

noncomputable def AVprob (F : Type) [Field F] [Fintype F] (n : ℕ)
    (V : Submodule F (Fin n → F)) : ℝ :=
  (Nat.card {X : Fin n → Fin n → F //
    (∀ i j, X i j = 1 ∨ X i j = -1) ∧
      Submodule.span F (Set.range X) = V} : ℝ) / ((2 : ℝ) ^ n) ^ n

noncomputable def SumGr (F : Type) [Field F] [Fintype F] (n : ℕ) (d : ℝ) : ℝ :=
  ∑' V : {V : Submodule F (Fin n → F) // IsGr F n d V}, AVprob F n V.1

noncomputable def LargeSum (F : Type) [Field F] [Fintype F] (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.Icc n (n * n),
    if 100 / Real.sqrt (n : ℝ) ≤ (2 : ℝ) ^ ((k : ℝ) / (n : ℝ) - (n : ℝ))
    then SumGr F n ((k : ℝ) / (n : ℝ)) else 0

noncomputable def claim_1 : Prop :=
  ∃ eps : ℕ → ℝ,
    Filter.Tendsto eps Filter.atTop (nhds 0) ∧
    ∀ᶠ n : ℕ in Filter.atTop,
      ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F],
        Nat.Prime (Fintype.card F) →
        (n : ℝ) ^ ((n : ℝ) / 2) < (Fintype.card F : ℝ) →
        LargeSum F n ≤ (1 + eps n) * (n : ℝ) ^ 2 / (2 : ℝ) ^ n

end Audit.A3562s10
