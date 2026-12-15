import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3672s4

abbrev M (m n : ℕ) : Type := Matrix (Fin m) (Fin n) ℂ

def isHermitian {n : ℕ} (A : M n n) : Prop :=
  A.conjTranspose = A

noncomputable def descending (l : List ℝ) : List ℝ :=
  l.mergeSort (fun a b => decide (b ≤ a))

noncomputable def eigenvalues {n : ℕ} (A : M n n) : List ℝ :=
  descending (A.charpoly.roots.toList.map Complex.re)

noncomputable def singularValues {n : ℕ} (A : M n n) : List ℝ :=
  descending ((A * A.conjTranspose).charpoly.roots.toList.map
    (fun z : ℂ => Real.sqrt z.re))

def claim_1 : Prop :=
  ∀ n : ℕ, ∀ A : M n n,
    isHermitian A →
      singularValues A = descending ((eigenvalues A).map fun x => |x|)

end Audit.A3672s4
