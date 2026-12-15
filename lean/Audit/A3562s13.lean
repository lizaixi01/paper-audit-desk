import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3562s13

noncomputable def distInt (t : ℝ) : ℝ :=
  min (t - (⌊t⌋ : ℝ)) ((⌊t⌋ : ℝ) + 1 - t)

noncomputable def cubeFinset (n p : ℕ) [NeZero p] : Finset (Fin n → ZMod p) := by
  classical
  exact Finset.univ.filter (fun x : Fin n → ZMod p => ∀ i : Fin n, x i = 1 ∨ x i = -1)

noncomputable def probXIn (n p : ℕ) [NeZero p] (V : Submodule (ZMod p) (Fin n → ZMod p)) : ℝ := by
  classical
  exact ((cubeFinset n p).filter (fun x : Fin n → ZMod p => x ∈ V)).card / (2 : ℝ) ^ n

noncomputable def coordProb (μ : ℝ) (p : ℕ) [NeZero p] (y : ZMod p) : ℝ :=
  if y = 0 then 1 - μ else if y = 1 then μ / 2 else if y = -1 then μ / 2 else 0

noncomputable def probYIn (n p : ℕ) [NeZero p] (μ : ℝ) (V : Submodule (ZMod p) (Fin n → ZMod p)) : ℝ := by
  classical
  exact ∑ y ∈ Finset.univ.filter (fun y : Fin n → ZMod p => y ∈ V), ∏ i : Fin n, coordProb μ p (y i)

noncomputable def spectrumF (n p : ℕ) [NeZero p] (a : Fin n → ZMod p) (ξ : ZMod p) : ℝ :=
  ∏ j : Fin n, Real.sqrt (1 / 2 + 1 / 2 * Real.cos (2 * Real.pi * ((a j * ξ).val : ℝ) / (p : ℝ)))

noncomputable def spectrumLambda (n p : ℕ) [NeZero p] (a : Fin n → ZMod p) (eps2 : ℝ) : Finset (ZMod p) := by
  classical
  exact Finset.univ.filter (fun ξ : ZMod p => eps2 ≤ spectrumF n p a ξ)

noncomputable def lambdaNorm (n p : ℕ) [NeZero p] (a : Fin n → ZMod p) (eps2 : ℝ) (x : ZMod p) : ℝ :=
  Real.sqrt ((1 / ((spectrumLambda n p a eps2).card : ℝ) ^ 2) *
    ∑ ξ ∈ spectrumLambda n p a eps2, ∑ ξ' ∈ spectrumLambda n p a eps2,
      (distInt (((x * (ξ - ξ')).val : ℝ) / (p : ℝ))) ^ 2)

noncomputable def bohrSet (n p : ℕ) [NeZero p] (a : Fin n → ZMod p) (eps2 : ℝ) : Finset (ZMod p) := by
  classical
  exact Finset.univ.filter (fun x : ZMod p => lambdaNorm n p a eps2 x ≤ 1 / 100)

noncomputable def sumFinset {p : ℕ} [NeZero p] (A : Finset (ZMod p)) : Finset (ZMod p) :=
  (A ×ˢ A).image (fun q : ZMod p × ZMod p => q.1 + q.2)

noncomputable def isGr (n p : ℕ) [NeZero p] (d : ℚ) (V : Submodule (ZMod p) (Fin n → ZMod p)) : Prop := by
  classical
  exact (∀ x : Fin n → ZMod p, x ∈ V ↔ x ∈ Submodule.span (ZMod p)
    ((cubeFinset n p).filter (fun x : Fin n → ZMod p => x ∈ V) : Set (Fin n → ZMod p))) ∧
  (2 : ℝ) ^ ((d : ℝ) - 1 / (n : ℝ)) <
    (((cubeFinset n p).filter (fun x : Fin n → ZMod p => x ∈ V)).card : ℝ) ∧
  (((cubeFinset n p).filter (fun x : Fin n → ZMod p => x ∈ V)).card : ℝ) ≤ (2 : ℝ) ^ (d : ℝ)

noncomputable def isExceptional (n p : ℕ) [NeZero p] (eps0 eps1 : ℝ)
    (V : Submodule (ZMod p) (Fin n → ZMod p)) : Prop :=
  eps1 * probYIn n p (1 / 4 - eps0 / 100) V ≤ probXIn n p V

def claim_1 : Prop :=
  ∀ eps0 eps1 eps2 : ℝ,
    0 < eps0 → eps0 < 1 → 0 < eps1 → eps1 < eps0 → 0 < eps2 → eps2 < eps1 →
  ∃ C : ℝ, 0 < C ∧
  ∀ (n : ℕ), 0 < n →
  ∀ (p : ℕ) [NeZero p] [Fact p.Prime], (n : ℝ) ^ ((n : ℝ) / 2) < (p : ℝ) →
  ∀ (d : ℚ), (∃ k : ℕ, n ≤ k ∧ k ≤ n * n ∧ d = (k : ℚ) / (n : ℚ)) →
    ((3 / 4 + 2 * eps0) ^ n < (2 : ℝ) ^ ((d : ℝ) - (n : ℝ)) ∧
      (2 : ℝ) ^ ((d : ℝ) - (n : ℝ)) < 100 / Real.sqrt (n : ℝ)) →
  ∀ (V : Submodule (ZMod p) (Fin n → ZMod p)) (a : Fin n → ZMod p),
    a ≠ 0 →
    (∀ x : Fin n → ZMod p, x ∈ V ↔ ∑ j : Fin n, x j * a j = 0) →
    Module.finrank (ZMod p) V = n - 1 →
    isGr n p d V →
    isExceptional n p eps0 eps1 V →
    C⁻¹ * (2 : ℝ) ^ ((n : ℝ) - (d : ℝ)) ≤ ((bohrSet n p a eps2).card : ℝ) ∧
    ((bohrSet n p a eps2).card : ℝ) ≤ ((sumFinset (bohrSet n p a eps2)).card : ℝ) ∧
    ((sumFinset (bohrSet n p a eps2)).card : ℝ) ≤ C * (2 : ℝ) ^ ((n : ℝ) - (d : ℝ))

end Audit.A3562s13
