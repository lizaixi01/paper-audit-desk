import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3770s57

def turanAdjacency (r n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => if i.val % r = j.val % r then 0 else 1

def turanCliqueCount (r n s : ℕ) : ℕ :=
  ((Finset.univ : Finset (Fin n)).powersetCard s).filter
    (fun t => ∀ i ∈ t, ∀ j ∈ t,
      i.val % r ≠ j.val % r ∨ i = j) |>.card

noncomputable def turanSpectralRadius (r n : ℕ) : ℝ :=
  sSup {t : ℝ | ∃ v : Fin n → ℝ, v ≠ 0 ∧
    (turanAdjacency r n).mulVec v = t • v}

noncomputable def turanCharacteristicPolynomial (r n : ℕ) (x : ℝ) : ℝ :=
  x ^ r - ∑ s ∈ Finset.Icc 2 r,
    ((s - 1 : ℕ) : ℝ) * (turanCliqueCount r n s : ℝ) * x ^ (r - s)

def claim_1 : Prop :=
  ∀ (r n : ℕ) (x : ℝ), 0 < r → 0 < n →
    IsGreatest {y : ℝ | turanCharacteristicPolynomial r n y = 0} x ↔
      x = turanSpectralRadius r n

end Audit.A3770s57
