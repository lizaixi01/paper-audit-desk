import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3490s8

abbrev F3Space (N : ℕ) := Fin N → ZMod 3

def dotProd {N : ℕ} (a x : F3Space N) : ZMod 3 :=
  ∑ i, a i * x i

noncomputable def eFun (z : ZMod 3) : ℂ :=
  if z = 0 then 1
  else if z = 1 then (-1 / 2 : ℂ) + (Real.sqrt 3 / 2 : ℂ) * Complex.I
  else (-1 / 2 : ℂ) - (Real.sqrt 3 / 2 : ℂ) * Complex.I

noncomputable def hatA {N : ℕ} (A : Set (F3Space N)) (x : F3Space N) : ℂ :=
  (3 ^ N : ℂ)⁻¹ * ∑ a, A.indicator (fun a => eFun (dotProd a x)) a

noncomputable def spectrumSet {N : ℕ} (A : Set (F3Space N)) (ρ C : ℝ) : Set (F3Space N) :=
  {x | x ≠ 0 ∧ C * ρ ^ 2 ≤ ‖hatA A x‖}

def IsCapSet {N : ℕ} (A : Set (F3Space N)) : Prop :=
  ¬ ∃ a ∈ A, ∃ b ∈ A, ∃ c ∈ A, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ a + b + c = 0

def IsLargeCapSet {N : ℕ} (A : Set (F3Space N)) (ε ρ : ℝ) : Prop :=
  IsCapSet A ∧
  (A.ncard : ℝ) = ρ * (3 : ℝ) ^ N ∧
  (3 : ℝ) ^ N / (N : ℝ) ^ (1 + ε) < (A.ncard : ℝ)

def HasNoStrongIncrements {N : ℕ} (A : Set (F3Space N)) (ρ : ℝ) : Prop :=
  ∀ V : Submodule (ZMod 3) (F3Space N),
    ((N - Module.finrank (ZMod 3) V : ℕ) : ℝ) ≤ (N : ℝ) / 2 →
    ((A ∩ (V : Set (F3Space N))).ncard : ℝ) / ((V : Set (F3Space N)).ncard : ℝ) ≤
      ρ + 20 * ((N - Module.finrank (ZMod 3) V : ℕ) : ℝ) * ρ / (N : ℝ)

def claim_1 : Prop :=
  ∀ (N : ℕ) (ε : ℝ) (A : Set (F3Space N)) (ρ : ℝ),
    0 < N →
    0 < ε →
    ε ≤ 1 →
    0 < ρ →
    IsLargeCapSet A ε ρ →
    HasNoStrongIncrements A ρ →
    ∃ Cspec : ℝ, 0 < Cspec ∧
    ∃ f : ℝ → ℝ,
      Filter.Tendsto f (nhds 0) (nhds 0) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f t) ∧
      ∃ (H : Submodule (ZMod 3) (F3Space N)) (Lam : Set (F3Space N))
        (Hsub : F3Space N → Set (F3Space N)),
        (Module.finrank (ZMod 3) H : ℝ) = (N : ℝ) ^ (f ε) ∧
        (Lam.ncard : ℝ) = (N : ℝ) ^ (2 - f ε) ∧
        (∀ lam ∈ Lam, Hsub lam ⊆ (H : Set (F3Space N))) ∧
        (∃ C : ℝ, 0 < C ∧ ∀ lam ∈ Lam,
          C * (N : ℝ) ^ (1 - f ε) ≤ ((Hsub lam).ncard : ℝ)) ∧
        (∀ lam ∈ Lam, ∀ mu ∈ Lam, lam ≠ mu →
          Disjoint ((fun h => lam + h) '' Hsub lam) ((fun h => mu + h) '' Hsub mu)) ∧
        (∀ lam ∈ Lam, (fun h => lam + h) '' Hsub lam ⊆ spectrumSet A ρ Cspec) ∧
        ∀ W : Submodule (ZMod 3) (F3Space N),
          (((W : Set (F3Space N)) ∩ Lam).ncard : ℝ) ≤
            (Module.finrank (ZMod 3) W : ℝ) * (N : ℝ) ^ (f ε)

end Audit.A3490s8
