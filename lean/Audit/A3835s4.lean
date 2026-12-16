import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3835s4

noncomputable def turanAdj (r n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => if i.val % r = j.val % r then 0 else 1

noncomputable def turanCharPoly (r n : ℕ) : Polynomial ℝ :=
  (turanAdj r n).charpoly

noncomputable def muTuran (r n : ℕ) : ℝ :=
  sSup (spectrum ℝ (turanAdj r n))

def kClique (r n s : ℕ) : ℕ :=
  (Finset.univ.filter (fun t : Fin s → Fin n =>
    (∀ i j : Fin s, i ≠ j → (t i).val % r ≠ (t j).val % r))).card / s.factorial

noncomputable def turanPoly (r n : ℕ) : Polynomial ℝ :=
  Polynomial.X ^ r -
    ∑ s ∈ Finset.Icc 2 r, Polynomial.C ((s - 1 : ℕ) * kClique r n s : ℝ) * Polynomial.X ^ (r - s)

def claim_1 : Prop :=
  ∀ r n : ℕ, 2 ≤ r → r ≤ n →
    ∃ x : ℝ, (turanPoly r n).eval x = 0 ∧
      (∀ y : ℝ, (turanPoly r n).eval y = 0 → y ≤ x) ∧
      x = muTuran r n

end Audit.A3835s4
