import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3672s12

noncomputable def energy {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) : ℝ :=
  ((A * A.conjTranspose).charpoly.roots.toFinset.sum
    (fun e => ‖Complex.sqrt e‖))

noncomputable def entryNormOne {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) : ℝ :=
  ∑ i, ∑ j, (A i j).re

def claim_1 : Prop :=
  ∀ (m n : ℕ) (hmn : 0 < m ∧ m ≤ n)
    (A : Matrix (Fin m) (Fin n) ℂ)
    (α : ℝ)
    (hA : ∀ i j, 0 ≤ (A i j).re)
    (hα : ∀ i j, (A i j).re ≤ α)
    (hmax : ∃ i j, (A i j).re = α)
    (hnorm : (n : ℝ) * α ≤ entryNormOne A),
    energy A ≤
      entryNormOne A / Real.sqrt ((m : ℝ) * (n : ℝ)) +
        Real.sqrt (((m : ℝ) - 1) *
          (α * entryNormOne A - (entryNormOne A) ^ 2 / ((m : ℝ) * (n : ℝ))))

end Audit.A3672s12
