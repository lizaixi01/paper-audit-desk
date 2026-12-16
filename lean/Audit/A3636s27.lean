import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3636s27

noncomputable def bracketParity (r : ℕ) : ℝ := ((r % 2 : ℕ) : ℝ)

noncomputable def cycCos (m r i : ℕ) : ℝ :=
  Real.cos ((2 * (i : ℝ) - bracketParity r) * Real.pi / (m : ℝ))

noncomputable def pathCos1 (n j : ℕ) : ℝ :=
  Real.cos (2 * (j : ℝ) * Real.pi / ((n + 1 : ℕ) : ℝ))

noncomputable def pathCos2 (n j : ℕ) : ℝ :=
  Real.cos (2 * (j : ℝ) * Real.pi / (n : ℝ))

noncomputable def signedPath (n r : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun a b =>
    if b.val = a.val + 1 then (if a.val < r then (-1 : ℝ) else 1)
    else if a.val = b.val + 1 then (if b.val < r then (-1 : ℝ) else 1)
    else 0

noncomputable def signedCycle (m r : ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun a b =>
    if b.val = (a.val + 1) % m then (if a.val < r then (-1 : ℝ) else 1)
    else if a.val = (b.val + 1) % m then (if b.val < r then (-1 : ℝ) else 1)
    else 0

noncomputable def cartProduct {m n : ℕ} (A1 : Matrix (Fin m) (Fin m) ℝ)
    (A2 : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin m × Fin n) (Fin m × Fin n) ℝ :=
  Matrix.kroneckerMap (fun x y => x * y) A1 (1 : Matrix (Fin n) (Fin n) ℝ)
    + Matrix.kroneckerMap (fun x y => x * y) (1 : Matrix (Fin m) (Fin m) ℝ) A2

noncomputable def degMatrix {v : Type*} [Fintype v] [DecidableEq v]
    (M : Matrix v v ℝ) : Matrix v v ℝ :=
  Matrix.diagonal (fun a => ∑ b, |M a b|)

noncomputable def laplacian {v : Type*} [Fintype v] [DecidableEq v]
    (M : Matrix v v ℝ) : Matrix v v ℝ :=
  degMatrix M - M

noncomputable def sizeOf {v : Type*} [Fintype v] (M : Matrix v v ℝ) : ℝ :=
  (∑ a, ∑ b, |M a b|) / 2

noncomputable def avgDeg {v : Type*} [Fintype v] (M : Matrix v v ℝ) : ℝ :=
  2 * sizeOf M / (Fintype.card v : ℝ)

noncomputable def energyOf {v : Type*} [Fintype v] [DecidableEq v]
    (M : Matrix v v ℝ) : ℝ :=
  ((M.charpoly.map (algebraMap ℝ ℂ)).roots.map (fun x => ‖x‖)).sum

noncomputable def lapEnergyOf {v : Type*} [Fintype v] [DecidableEq v]
    (M : Matrix v v ℝ) : ℝ :=
  ((M.charpoly.map (algebraMap ℝ ℂ)).roots.map
    (fun x => ‖x - (avgDeg M : ℂ)‖)).sum

def claim_1 : Prop :=
  ∀ (m n r₁ r₂ : ℕ), 1 ≤ m → 1 ≤ n → r₁ ≤ m → r₂ + 1 ≤ n →
    let A := cartProduct (signedCycle m r₁) (signedPath n r₂)
    let L := laplacian A
    A.charpoly
        = ∏ p : Fin m × Fin n,
            (Polynomial.X
              - Polynomial.C (2 * (cycCos m r₁ (p.1.val + 1) + pathCos1 n (p.2.val + 1))))
      ∧ energyOf A
        = 2 * ∑ i : Fin m, ∑ j : Fin n,
            |cycCos m r₁ (i.val + 1) + pathCos1 n (j.val + 1)|
      ∧ L.charpoly
        = ∏ p : Fin m × Fin n,
            (Polynomial.X
              - Polynomial.C (2 * (2 - cycCos m r₁ (p.1.val + 1) + pathCos2 n (p.2.val + 1))))
      ∧ (∀ i : Fin m, ∀ j : Fin n,
            ¬ (r₁ % 2 = 0 ∧ i.val = m - 1 ∧ j.val = n - 1) →
              0 < 2 * (2 - cycCos m r₁ (i.val + 1) + pathCos2 n (j.val + 1)))
      ∧ (r₁ % 2 = 0 →
            2 * (2 - cycCos m r₁ ((m - 1) + 1) + pathCos2 n ((n - 1) + 1)) = 0)
      ∧ lapEnergyOf L
        = 2 * ∑ i : Fin m, ∑ j : Fin n,
            |1 - 1 / (n : ℝ) - cycCos m r₁ (i.val + 1) + pathCos2 n (j.val + 1)|

end Audit.A3636s27
