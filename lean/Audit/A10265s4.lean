import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10265s4

open scoped BigOperators

noncomputable def outer (m n : ℕ) (u : Fin m → ℝ) (v : Fin n → ℝ) :
    Matrix (Fin m) (Fin n) ℝ :=
  fun i j => u i * v j

noncomputable def inputCorr (N1 P : ℕ) (x : Fin P → Fin N1 → ℝ) :
    Matrix (Fin N1) (Fin N1) ℝ :=
  fun i j => ∑ μ : Fin P, x μ i * x μ j

noncomputable def ioCorr (N1 N3 P : ℕ)
    (x : Fin P → Fin N1 → ℝ) (y : Fin P → Fin N3 → ℝ) :
    Matrix (Fin N3) (Fin N1) ℝ :=
  fun i j => ∑ μ : Fin P, y μ i * x μ j

noncomputable def batchRhs21 (N1 N2 N3 P : ℕ)
    (x : Fin P → Fin N1 → ℝ) (y : Fin P → Fin N3 → ℝ)
    (A : Matrix (Fin N2) (Fin N1) ℝ)
    (B : Matrix (Fin N3) (Fin N2) ℝ) :
    Matrix (Fin N2) (Fin N1) ℝ :=
  ∑ μ : Fin P,
    Matrix.transpose B *
      (outer N3 N1 (y μ) (x μ) - (B * A) * outer N1 N1 (x μ) (x μ))

noncomputable def batchRhs32 (N1 N2 N3 P : ℕ)
    (x : Fin P → Fin N1 → ℝ) (y : Fin P → Fin N3 → ℝ)
    (A : Matrix (Fin N2) (Fin N1) ℝ)
    (B : Matrix (Fin N3) (Fin N2) ℝ) :
    Matrix (Fin N3) (Fin N2) ℝ :=
  ∑ μ : Fin P,
    (outer N3 N1 (y μ) (x μ) - (B * A) * outer N1 N1 (x μ) (x μ)) *
      Matrix.transpose A

noncomputable def corrRhs21 (N1 N2 N3 P : ℕ)
    (x : Fin P → Fin N1 → ℝ) (y : Fin P → Fin N3 → ℝ)
    (A : Matrix (Fin N2) (Fin N1) ℝ)
    (B : Matrix (Fin N3) (Fin N2) ℝ) :
    Matrix (Fin N2) (Fin N1) ℝ :=
  Matrix.transpose B *
    (ioCorr N1 N3 P x y - (B * A) * inputCorr N1 P x)

noncomputable def corrRhs32 (N1 N2 N3 P : ℕ)
    (x : Fin P → Fin N1 → ℝ) (y : Fin P → Fin N3 → ℝ)
    (A : Matrix (Fin N2) (Fin N1) ℝ)
    (B : Matrix (Fin N3) (Fin N2) ℝ) :
    Matrix (Fin N3) (Fin N2) ℝ :=
  (ioCorr N1 N3 P x y - (B * A) * inputCorr N1 P x) *
    Matrix.transpose A

def claim_1 : Prop :=
  ∀ (N1 N2 N3 P : ℕ)
    (x : Fin P → Fin N1 → ℝ)
    (y : Fin P → Fin N3 → ℝ)
    (rate tau : ℝ),
    0 < rate →
    tau = rate⁻¹ →
    ∀ (W21 : ℝ → Matrix (Fin N2) (Fin N1) ℝ)
      (W32 : ℝ → Matrix (Fin N3) (Fin N2) ℝ),
      (∀ t : ℝ, 0 ≤ t →
        (∀ i : Fin N2, ∀ j : Fin N1,
          HasDerivAt (fun s : ℝ => W21 s i j)
            (rate * ((batchRhs21 N1 N2 N3 P x y (W21 t) (W32 t)) i j)) t) ∧
        (∀ i : Fin N3, ∀ j : Fin N2,
          HasDerivAt (fun s : ℝ => W32 s i j)
            (rate * ((batchRhs32 N1 N2 N3 P x y (W21 t) (W32 t)) i j)) t)) →
      (∀ t : ℝ, 0 ≤ t →
        (∀ i : Fin N2, ∀ j : Fin N1,
          HasDerivAt (fun s : ℝ => W21 s i j)
            (tau⁻¹ * ((corrRhs21 N1 N2 N3 P x y (W21 t) (W32 t)) i j)) t) ∧
        (∀ i : Fin N3, ∀ j : Fin N2,
          HasDerivAt (fun s : ℝ => W32 s i j)
            (tau⁻¹ * ((corrRhs32 N1 N2 N3 P x y (W21 t) (W32 t)) i j)) t))

end Audit.A10265s4
