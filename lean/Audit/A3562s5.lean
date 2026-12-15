import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3562s5

noncomputable def μVal (ε₀ : ℝ) : ℝ := 1 / 4 - ε₀ / 100

noncomputable def yWeight (p : ℕ) (μ : ℝ) (x : ZMod p) : ℝ :=
  if x = 0 then 1 - μ else if x = 1 ∨ x = -1 then μ / 2 else 0

noncomputable def cubeSet (n p : ℕ) : Set (Fin n → ZMod p) := {x | ∀ i, x i = 1 ∨ x i = -1}

noncomputable def Dset (n : ℕ) : Set ℝ := {d | ∃ k : ℤ, d = (k : ℝ) / (n : ℝ) ∧ 1 ≤ d ∧ d ≤ n}

noncomputable def isNontrivialHyperplane (n p : ℕ) [Fact p.Prime]
    (V : Submodule (ZMod p) (Fin n → ZMod p)) : Prop :=
  Module.finrank (ZMod p) V = n - 1 ∧
    Submodule.span (ZMod p) ((V : Set (Fin n → ZMod p)) ∩ cubeSet n p) = V

noncomputable def combGr (n p : ℕ) [Fact p.Prime] (d : ℝ) :
    Set (Submodule (ZMod p) (Fin n → ZMod p)) :=
  {V | isNontrivialHyperplane n p V ∧
    (2 : ℝ) ^ (d - 1 / (n : ℝ)) <
      (((V : Set (Fin n → ZMod p)) ∩ cubeSet n p).ncard : ℝ) ∧
    (((V : Set (Fin n → ZMod p)) ∩ cubeSet n p).ncard : ℝ) ≤ (2 : ℝ) ^ d}

noncomputable def probX (n p : ℕ) [Fact p.Prime]
    (V : Submodule (ZMod p) (Fin n → ZMod p)) : ℝ :=
  (((V : Set (Fin n → ZMod p)) ∩ cubeSet n p).ncard : ℝ) / (2 : ℝ) ^ n

open Classical in
noncomputable def probY (n p : ℕ) [Fact p.Prime] (μ : ℝ)
    (V : Submodule (ZMod p) (Fin n → ZMod p)) : ℝ :=
  ∑ y : Fin n → ZMod p, if y ∈ V then ∏ j : Fin n, yWeight p μ (y j) else 0

noncomputable def isUnexceptional (n p : ℕ) [Fact p.Prime] (μ ε₁ : ℝ)
    (V : Submodule (ZMod p) (Fin n → ZMod p)) : Prop :=
  probX n p V < ε₁ * probY n p μ V

noncomputable def mVal (n : ℕ) (ε₀ : ℝ) : ℕ := ⌊ε₀ * (n : ℝ) / 100 + 1 / 2⌋₊

open Classical in
noncomputable def probB (n p : ℕ) [Fact p.Prime] (μ : ℝ)
    (V : Submodule (ZMod p) (Fin n → ZMod p)) (m : ℕ) : ℝ :=
  ∑ y : Fin m → (Fin n → ZMod p),
    if (∀ i, y i ∈ V) ∧ LinearIndependent (ZMod p) y then
      ∏ i : Fin m, ∏ j : Fin n, yWeight p μ (y i j)
    else 0

def claim_1 : Prop :=
  ∀ ε₀ : ℝ, 0 < ε₀ → ε₀ < 1 →
  ∀ ε₁ : ℝ, 0 < ε₁ →
  ∀ δ : ℝ, 0 < δ →
  ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
  ∀ (p : ℕ) [Fact p.Prime], (n : ℝ) ^ ((n : ℝ) / 2) < (p : ℝ) →
  ∀ d : ℝ, d ∈ Dset n →
  (3 / 4 + 2 * ε₀) ^ (n : ℝ) < (2 : ℝ) ^ (d - (n : ℝ)) →
  (2 : ℝ) ^ (d - (n : ℝ)) < 100 / Real.sqrt (n : ℝ) →
  ∀ V : Submodule (ZMod p) (Fin n → ZMod p),
  V ∈ combGr n p d →
  isUnexceptional n p (μVal ε₀) ε₁ V →
  probB n p (μVal ε₀) V (mVal n ε₀) ≥
    (2 : ℝ) ^ (-δ * (n : ℝ)) *
      ((2 : ℝ) ^ (d - (n : ℝ)) / ε₁) ^ (mVal n ε₀)

end Audit.A3562s5
