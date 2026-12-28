import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10219s72

open scoped BigOperators

noncomputable def samplingProb (n1 n2 m : ℕ) : ℝ :=
  (m : ℝ) / ((n1 : ℝ) * (n2 : ℝ))

noncomputable def ambientDim (n1 n2 : ℕ) : ℝ :=
  ((max n1 n2 : ℕ) : ℝ)

noncomputable def bernoulliWeight (n1 n2 : ℕ) (p : ℝ)
    (δ : Fin n1 → Fin n2 → Bool) : ℝ :=
  ∏ a : Fin n1, ∏ b : Fin n2, if δ a b then p else 1 - p

noncomputable def entryMax (n1 n2 : ℕ)
    (E : Matrix (Fin n1) (Fin n2) ℝ) : ℝ :=
  sSup (Set.range (fun x : Fin n1 × Fin n2 => |E x.1 x.2|))

noncomputable def rowDiagNorm (n1 n2 : ℕ)
    (E : Matrix (Fin n1) (Fin n2) ℝ)
    (δ : Fin n1 → Fin n2 → Bool) : ℝ :=
  sSup (Set.range (fun a : Fin n1 =>
    ∑ b : Fin n2,
      (if δ a b then (1 : ℝ) else 0) * (E a b) ^ 2))

noncomputable def colDiagNorm (n1 n2 : ℕ)
    (E : Matrix (Fin n1) (Fin n2) ℝ)
    (δ : Fin n1 → Fin n2 → Bool) : ℝ :=
  sSup (Set.range (fun b : Fin n2 =>
    ∑ a : Fin n1,
      (if δ a b then (1 : ℝ) else 0) * (E a b) ^ 2))

def claim_1 : Prop :=
  ∀ (n1 n2 m : ℕ) (q : ℝ) (h1 : 0 < n1) (h2 : 0 < n2),
    m ≤ n1 * n2 → 1 ≤ q →
    ∀ E : Matrix (Fin n1) (Fin n2) ℝ,
      (∑ δ : (Fin n1 → Fin n2 → Bool),
        bernoulliWeight n1 n2 (samplingProb n1 n2 m) δ *
          max
            (Real.rpow (rowDiagNorm n1 n2 E δ) q)
            (Real.rpow (colDiagNorm n1 n2 E δ) q))
      ≤ 4 * Real.rpow
        (2 * ambientDim n1 n2 * samplingProb n1 n2 m *
          (entryMax n1 n2 E) ^ 2) q

end Audit.A10219s72
