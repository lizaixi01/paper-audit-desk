import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3759s50

open Submodule

def CodePoints (F : Type) [Field F] (n k : ℕ) : Type := Fin n → (Fin k → F)

def FullRank {F : Type} [Field F] {n k : ℕ} (c : CodePoints F n k) : Prop :=
  Submodule.span F (Set.range c) = ⊤

def HasDistance {F : Type} [Field F] {n k : ℕ} (c : CodePoints F n k) (d : ℕ) : Prop :=
  ∀ φ : (Fin k → F) →ₗ[F] F, φ ≠ 0 →
    {i : Fin n | φ (c i) = 0}.ncard ≤ n - d

def LocAtMost {F : Type} [Field F] {n k : ℕ} (c : CodePoints F n k) (i : Fin n) (r : ℕ) : Prop :=
  ∃ (R : Finset (Fin n)) (lam : Fin n → F),
    R.card = r ∧ c i = ∑ j ∈ R, lam j • c j

def HasInfoLocality {F : Type} [Field F] {n k : ℕ} (c : CodePoints F n k) (r : ℕ) : Prop :=
  ∃ I : Finset (Fin n),
    Submodule.span F (c '' (I : Set (Fin n))) = ⊤ ∧
    ∀ i ∈ I, LocAtMost c i r

def claim_1 : Prop :=
  ∀ (F : Type) [Field F] (n k d r : ℕ),
    ¬ r ∣ k →
    ∀ c : CodePoints F n k,
      FullRank c →
      HasDistance c d →
      HasInfoLocality c r →
      ∃ c' : CodePoints F (n + 1) (k + 1),
        FullRank c' ∧ HasDistance c' d ∧ HasInfoLocality c' r

end Audit.A3759s50
