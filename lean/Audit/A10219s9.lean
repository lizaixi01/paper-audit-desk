import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10219s9

open scoped BigOperators Classical

noncomputable def frobNorm {n1 n2 : ℕ} (A : Matrix (Fin n1) (Fin n2) ℝ) : ℝ :=
  Real.sqrt (∑ i : Fin n1, ∑ j : Fin n2, (A i j) ^ 2)

noncomputable def matTrace {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ∑ i : Fin n, A i i

def IsOrthProjRank {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) (r : ℕ) : Prop :=
  Matrix.transpose P = P ∧ P * P = P ∧ matTrace P = (r : ℝ)

noncomputable def eab {n1 n2 : ℕ} (a : Fin n1) (b : Fin n2) :
    Matrix (Fin n1) (Fin n2) ℝ :=
  fun i j => if i = a ∧ j = b then (1 : ℝ) else 0

noncomputable def projT {n1 n2 : ℕ}
    (PU : Matrix (Fin n1) (Fin n1) ℝ)
    (PV : Matrix (Fin n2) (Fin n2) ℝ)
    (X : Matrix (Fin n1) (Fin n2) ℝ) : Matrix (Fin n1) (Fin n2) ℝ :=
  (PU * X) + (X * PV) - ((PU * X) * PV)

noncomputable def projOmega {n1 n2 : ℕ}
    (δ : Fin n1 → Fin n2 → Bool)
    (X : Matrix (Fin n1) (Fin n2) ℝ) : Matrix (Fin n1) (Fin n2) ℝ :=
  fun a b => if δ a b = true then X a b else 0

noncomputable def operatorNorm {n1 n2 : ℕ}
    (Φ : Matrix (Fin n1) (Fin n2) ℝ → Matrix (Fin n1) (Fin n2) ℝ) : ℝ :=
  sSup {t : ℝ | ∃ X : Matrix (Fin n1) (Fin n2) ℝ,
    frobNorm X ≤ 1 ∧ t = frobNorm (Φ X)}

noncomputable def residualOperator {n1 n2 : ℕ}
    (PU : Matrix (Fin n1) (Fin n1) ℝ)
    (PV : Matrix (Fin n2) (Fin n2) ℝ)
    (p : ℝ)
    (δ : Fin n1 → Fin n2 → Bool) :
    Matrix (Fin n1) (Fin n2) ℝ → Matrix (Fin n1) (Fin n2) ℝ :=
  fun X =>
    projT PU PV (projOmega δ (projT PU PV X)) - p • projT PU PV X

noncomputable def Zval {n1 n2 : ℕ}
    (PU : Matrix (Fin n1) (Fin n1) ℝ)
    (PV : Matrix (Fin n2) (Fin n2) ℝ)
    (p : ℝ)
    (δ : Fin n1 → Fin n2 → Bool) : ℝ :=
  (1 / p) * operatorNorm (residualOperator PU PV p δ)

noncomputable def bernWeight (n1 n2 : ℕ) (p : ℝ)
    (δ : Fin n1 → Fin n2 → Bool) : ℝ :=
  ∏ a : Fin n1, ∏ b : Fin n2,
    if δ a b = true then p else 1 - p

noncomputable def bernExpect (n1 n2 : ℕ) (p : ℝ)
    (f : (Fin n1 → Fin n2 → Bool) → ℝ) : ℝ :=
  ∑ δ : Fin n1 → Fin n2 → Bool, bernWeight n1 n2 p δ * f δ

noncomputable def bernProb (n1 n2 : ℕ) (p : ℝ)
    (event : (Fin n1 → Fin n2 → Bool) → Prop) : ℝ :=
  ∑ δ : Fin n1 → Fin n2 → Bool,
    if event δ then bernWeight n1 n2 p δ else 0

def claim_1 : Prop :=
  ∃ C_R' : ℝ, 0 < C_R' ∧ ∃ gamma0' : ℝ, 0 < gamma0' ∧
    ∀ (n1 n2 r m : ℕ) (mu0 : ℝ)
      (PU : Matrix (Fin n1) (Fin n1) ℝ)
      (PV : Matrix (Fin n2) (Fin n2) ℝ),
      let n : ℕ := Nat.max n1 n2
      let p : ℝ := (m : ℝ) / ((n1 : ℝ) * (n2 : ℝ))
      let scale : ℝ := Real.sqrt
        (mu0 * (n : ℝ) * (r : ℝ) * Real.log (n : ℝ) / (m : ℝ))
      let Zf : (Fin n1 → Fin n2 → Bool) → ℝ :=
        fun δ => Zval PU PV p δ
      let EZ : ℝ := bernExpect n1 n2 p Zf
      0 < n1 →
      0 < n2 →
      0 < r →
      0 < m →
      m ≤ n1 * n2 →
      0 < mu0 →
      IsOrthProjRank PU r →
      IsOrthProjRank PV r →
      (∀ (a : Fin n1) (b : Fin n2),
        (frobNorm (projT PU PV (eab a b))) ^ 2 ≤
          2 * mu0 * (r : ℝ) / (n : ℝ)) →
      (C_R' * scale < 1 → EZ ≤ C_R' * scale) ∧
      (EZ ≤ 1 → ∀ lam : ℝ, 0 < lam →
        bernProb n1 n2 p (fun δ => |Zf δ - EZ| > lam * scale) ≤
          3 * Real.exp (-(gamma0' *
            min (lam ^ 2 * Real.log (n : ℝ))
              (lam * Real.sqrt
                (((m : ℝ) * Real.log (n : ℝ)) /
                  (mu0 * (n : ℝ) * (r : ℝ)))))))

end Audit.A10219s9
