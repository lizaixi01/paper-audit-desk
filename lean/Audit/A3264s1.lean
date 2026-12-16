import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3264s1

open Matrix

abbrev E (n : ℕ) : Type := Fin n → ℚ

def E_Z (n : ℕ) : Set (E n) := {v | ∀ i, ∃ z : ℤ, v i = z}

abbrev EndE (n : ℕ) : Type := Matrix (Fin n) (Fin n) ℚ

def EndE_Z (n : ℕ) : Set (EndE n) := {φ | ∀ i j, ∃ z : ℤ, φ i j = z}

abbrev EndE_R (n : ℕ) : Type := Matrix (Fin n) (Fin n) ℝ

noncomputable def toRealEnd (n : ℕ) (φ : EndE n) : EndE_R n :=
  φ.map (fun q => (q : ℝ))

noncomputable def opNorm (n : ℕ) (normE : (Fin n → ℝ) → ℝ) (φ : EndE_R n) : ℝ :=
  ⨆ (v : {v : Fin n → ℝ // normE v = 1}), normE (φ.mulVec v.val)

noncomputable def heightH (n : ℕ) (normE : (Fin n → ℝ) → ℝ) (φ : EndE n) : ℝ :=
  max 1 (opNorm n normE (toRealEnd n φ))

noncomputable def absNorm (n : ℕ) (φ : EndE_R n) : ℝ :=
  ⨆ i, ⨆ j, |φ i j|

noncomputable def heightClass (n : ℕ) (φ : EndE n) : ℝ :=
  absNorm n (toRealEnd n φ)

def claim_1 : Prop :=
  ∀ (n : ℕ), 0 < n →
    ∀ (normE : (Fin n → ℝ) → ℝ),
      (∀ v, 0 ≤ normE v) →
      (∀ v, normE v = 0 ↔ v = 0) →
      (∀ (a : ℝ) (v : Fin n → ℝ), normE (a • v) = |a| * normE v) →
      (∀ u v, normE (u + v) ≤ normE u + normE v) →
      ∃ C : ℝ, 0 < C ∧
        ∀ φ : EndE n, φ ∈ EndE_Z n →
          (1 / C) * heightClass n φ ≤ heightH n normE φ ∧
          heightH n normE φ ≤ C * heightClass n φ

end Audit.A3264s1
