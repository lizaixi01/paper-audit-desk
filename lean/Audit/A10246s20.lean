import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10246s20

noncomputable def dotv {n : ℕ} (x y : Fin n → ℝ) : ℝ :=
  ∑ i, x i * y i

noncomputable def mv {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (x : Fin m → ℝ) : Fin n → ℝ :=
  fun i => ∑ j, A i j * x j

noncomputable def matB {n m : ℕ} (b : Fin m → Fin n → ℝ) :
    Matrix (Fin n) (Fin m) ℝ :=
  fun i j => b j i

noncomputable def qval {n : ℕ} (g : Fin n → ℝ)
    (H : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  dotv g (mv H⁻¹ g)

noncomputable def rvec {n m : ℕ} (g : Fin n → ℝ)
    (b : Fin m → Fin n → ℝ) (H : Matrix (Fin n) (Fin n) ℝ) :
    Fin m → ℝ :=
  fun j => dotv g (mv H⁻¹ (fun i => matB b i j))

noncomputable def Smat {n m : ℕ} (b : Fin m → Fin n → ℝ)
    (H : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  fun j l =>
    dotv (fun i => matB b i j)
      (mv H⁻¹ (fun i => matB b i l))

noncomputable def cvec {m : ℕ} (Jc limit : Fin m → ℝ) :
    Fin m → ℝ :=
  fun i => Jc i - limit i

noncomputable def dualExpression {n m : ℕ} (g : Fin n → ℝ)
    (b : Fin m → Fin n → ℝ) (H : Matrix (Fin n) (Fin n) ℝ)
    (Jc limit : Fin m → ℝ) (delta : ℝ) (lam : ℝ)
    (nu : Fin m → ℝ) : ℝ :=
  (-1 / (2 * lam)) *
      (qval g H - 2 * dotv (rvec g b H) nu +
        dotv nu (mv (Smat b H) nu)) +
    dotv nu (cvec Jc limit) - (lam * delta / 2)

noncomputable def dualValueSet {n m : ℕ} (g : Fin n → ℝ)
    (b : Fin m → Fin n → ℝ) (H : Matrix (Fin n) (Fin n) ℝ)
    (Jc limit : Fin m → ℝ) (delta : ℝ) : Set ℝ :=
  { v : ℝ |
      ∃ (lam : ℝ) (nu : Fin m → ℝ),
        0 ≤ lam ∧ lam ≠ 0 ∧ (∀ i, 0 ≤ nu i) ∧
          v = dualExpression g b H Jc limit delta lam nu }

noncomputable def symmetricMatrix {n : ℕ}
    (H : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ i j, H i j = H j i

noncomputable def positiveDefinite {n : ℕ}
    (H : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  symmetricMatrix H ∧
    ∀ x : Fin n → ℝ, x ≠ 0 → 0 < dotv x (mv H x)

noncomputable def primalFeasible {n m : ℕ}
    (b : Fin m → Fin n → ℝ) (H : Matrix (Fin n) (Fin n) ℝ)
    (Jc limit : Fin m → ℝ) (delta : ℝ) : Prop :=
  ∃ x : Fin n → ℝ,
    (∀ i : Fin m, cvec Jc limit i + dotv (b i) x ≤ 0) ∧
      (1 / 2) * dotv x (mv H x) ≤ delta

def claim_1 : Prop :=
  ∀ (n m : ℕ) (g : Fin n → ℝ) (b : Fin m → Fin n → ℝ)
    (H : Matrix (Fin n) (Fin n) ℝ) (Jc limit : Fin m → ℝ)
    (delta : ℝ),
    0 < delta →
    positiveDefinite H →
    primalFeasible b H Jc limit delta →
    ∃ M : ℝ, IsLUB (dualValueSet g b H Jc limit delta) M

end Audit.A10246s20
