import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10246s44

open scoped Classical

def dot {n : ℕ} (u v : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, u i * v i

def matVec {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) : Fin n → ℝ :=
  fun i => ∑ j : Fin n, A i j * v j

def Symm {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ i j : Fin n, H i j = H j i

def PosDef {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ x : Fin n → ℝ, x ≠ 0 → 0 < dot x (matVec H x)

noncomputable def qVal {n : ℕ} (g : Fin n → ℝ) (H : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  dot g (matVec (H⁻¹) g)

noncomputable def rVal {n : ℕ} (g b : Fin n → ℝ) (H : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  dot g (matVec (H⁻¹) b)

noncomputable def sVal {n : ℕ} (b : Fin n → ℝ) (H : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  dot b (matVec (H⁻¹) b)

def LambdaA (c r : ℝ) : Set ℝ :=
  {lam : ℝ | 0 < lam * c - r ∧ 0 ≤ lam}

def LambdaB (c r : ℝ) : Set ℝ :=
  {lam : ℝ | lam * c - r ≤ 0 ∧ 0 ≤ lam}

noncomputable def Proj (x : ℝ) (S : Set ℝ) : ℝ :=
  if h : ∃ y : ℝ, y ∈ closure S ∧ ∀ z : ℝ, z ∈ closure S → |x - y| ≤ |x - z| then
    Classical.choose h
  else
    x

noncomputable def fA (q r s c δ lam : ℝ) : ℝ :=
  (1 / (2 * lam)) * (r ^ 2 / s - q) + (lam / 2) * (c ^ 2 / s - δ) - r * c / s

noncomputable def fB (q δ lam : ℝ) : ℝ :=
  -(1 / 2) * (q / lam + lam * δ)

noncomputable def lambdaA (q r s c δ : ℝ) : ℝ :=
  Real.sqrt ((q - r ^ 2 / s) / (δ - c ^ 2 / s))

noncomputable def lambdaB (q δ : ℝ) : ℝ :=
  Real.sqrt (q / δ)

noncomputable def dualFunc (q r s c δ : ℝ) (lam : ℝ) : ℝ :=
  if 0 < lam * c - r then
    fA q r s c δ lam
  else
    fB q δ lam

def IsArgMax (f : ℝ → ℝ) (S : Set ℝ) (x : ℝ) : Prop :=
  x ∈ S ∧ ∀ y : ℝ, y ∈ S → f y ≤ f x

def StrictlyFeasible {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ)
    (c δ : ℝ) : Prop :=
  ∃ x : Fin n → ℝ, dot b x + c < 0 ∧ dot x (matVec H x) < δ

def claim_1 : Prop :=
  ∀ (n : ℕ) (g b : Fin n → ℝ) (c δ : ℝ)
    (H : Matrix (Fin n) (Fin n) ℝ),
    δ > 0 → Symm H → PosDef H → StrictlyFeasible H b c δ →
      let q := qVal g H
      let r := rVal g b H
      let s := sVal b H
      let la := lambdaA q r s c δ
      let lb := lambdaB q δ
      let las := Proj la (LambdaA c r)
      let lbs := Proj lb (LambdaB c r)
      let lstar := if fA q r s c δ las ≥ fB q δ lbs then las else lbs
      IsArgMax (dualFunc q r s c δ) {lam : ℝ | 0 ≤ lam} lstar

end Audit.A10246s44
