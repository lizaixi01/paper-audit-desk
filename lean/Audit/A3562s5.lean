import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3562s5

open Filter

noncomputable def cubeSet (n p : ℕ) [NeZero p] : Set (Fin n → ZMod p) :=
  {v | ∀ i, v i = 1 ∨ v i = -1}

noncomputable def wtY (n p : ℕ) [NeZero p] (μ : ℝ) (v : Fin n → ZMod p) : ℝ :=
  ∏ i, if v i = 0 then 1 - μ else if v i = 1 ∨ v i = -1 then μ / 2 else 0

noncomputable def probXIn (n p : ℕ) [NeZero p] (V : Submodule (ZMod p) (Fin n → ZMod p)) : ℝ :=
  ((cubeSet n p ∩ (V : Set (Fin n → ZMod p))).ncard : ℝ) / (2 : ℝ) ^ n

noncomputable def probYIn (n p : ℕ) [NeZero p] (μ : ℝ) (V : Submodule (ZMod p) (Fin n → ZMod p)) : ℝ :=
  ∑ v : Fin n → ZMod p, Set.indicator (V : Set (Fin n → ZMod p)) (fun v => wtY n p μ v) v

noncomputable def probBEvent (n m p : ℕ) [NeZero p] (μ : ℝ) (V : Submodule (ZMod p) (Fin n → ZMod p)) : ℝ :=
  ∑ Y : Fin m → (Fin n → ZMod p),
    Set.indicator {Y : Fin m → (Fin n → ZMod p) | (∀ i, Y i ∈ V) ∧ LinearIndependent (ZMod p) Y}
      (fun Y => ∏ i, wtY n p μ (Y i)) Y

def IsGr (n p : ℕ) [NeZero p] (d : ℝ) (V : Submodule (ZMod p) (Fin n → ZMod p)) : Prop :=
  (∃ k : ℤ, d = (k : ℝ) / (n : ℝ))
  ∧ 1 ≤ d
  ∧ d ≤ (n : ℝ)
  ∧ Module.finrank (ZMod p) V = n - 1
  ∧ Submodule.span (ZMod p) {v : Fin n → ZMod p | (∀ i, v i = 1 ∨ v i = -1) ∧ v ∈ V} = V
  ∧ (2 : ℝ) ^ (d - 1 / (n : ℝ)) < (({v : Fin n → ZMod p | (∀ i, v i = 1 ∨ v i = -1) ∧ v ∈ V}.ncard : ℝ))
  ∧ (({v : Fin n → ZMod p | (∀ i, v i = 1 ∨ v i = -1) ∧ v ∈ V}.ncard : ℝ)) ≤ (2 : ℝ) ^ d

def IsUnexceptional (n p : ℕ) [NeZero p] (μ ε₁ : ℝ) (V : Submodule (ZMod p) (Fin n → ZMod p)) : Prop :=
  probXIn n p V < ε₁ * probYIn n p μ V

def claim_1 : Prop :=
  ∀ ε₀ ε₁ : ℝ, 0 < ε₀ → ε₀ < 1 → 0 < ε₁ → ε₁ < ε₀ →
    ∃ a : ℕ → ℝ,
      Asymptotics.IsLittleO Filter.atTop a (fun n : ℕ => (n : ℝ))
      ∧ ∀ᶠ n : ℕ in Filter.atTop,
        ∀ (p : ℕ) [NeZero p], Nat.Prime p → (n : ℝ) ^ ((n : ℝ) / 2) < (p : ℝ) →
        ∀ d : ℝ, ∀ V : Submodule (ZMod p) (Fin n → ZMod p),
          IsGr n p d V →
          IsUnexceptional n p (1 / 4 - ε₀ / 100) ε₁ V →
          ((3 : ℝ) / 4 + 2 * ε₀) ^ n < (2 : ℝ) ^ (d - (n : ℝ)) →
          (2 : ℝ) ^ (d - (n : ℝ)) < 100 / Real.sqrt (n : ℝ) →
          (2 : ℝ) ^ (-(a n)) * ((2 : ℝ) ^ (d - (n : ℝ)) / ε₁) ^ (⌊ε₀ * (n : ℝ) / 100 + 1 / 2⌋₊)
            ≤ probBEvent n (⌊ε₀ * (n : ℝ) / 100 + 1 / 2⌋₊) p (1 / 4 - ε₀ / 100) V

end Audit.A3562s5
