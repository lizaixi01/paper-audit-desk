import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4292s5

open Finset Filter
open scoped Classical Topology

abbrev Draw (n d : ℕ) := Fin (d/2) → Equiv.Perm (Fin n)

noncomputable def occurrence {n d : ℕ} (g : Draw n d) (u v : Fin n) : ℝ :=
  ∑ j, if g j u = v then (1:ℝ) else 0

noncomputable def mat {n d : ℕ} (g : Draw n d) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun u v => occurrence g u v + occurrence g v u

theorem symmetricDraw {n d : ℕ} (g : Draw n d) : (mat g).IsHermitian := by
  ext i j
  simp [mat,add_comm]

noncomputable def eig {n d : ℕ} (g : Draw n d) (i : Fin n) : ℝ :=
  (symmetricDraw g).eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm i)

noncomputable def proportion {n d : ℕ} (D : Finset (Draw n d)) (P : Draw n d → Prop) : ℝ :=
  ((D.filter P).card : ℝ) / D.card

def claim_1 : Prop :=
  ∀ d : ℕ, 4 ≤ d → Even d → ∃ η C : ℝ, 0 < η ∧ 0 ≤ C ∧
    ∀ᶠ n : ℕ in atTop, ∀ hn : 2 ≤ n,
      let D := (univ : Finset (Draw n d))
      let q := 1 / (n:ℝ)^(d-1)
      let r := C / (n:ℝ)^(2*d-2)
      |proportion D (fun g => max (eig g ⟨1,hn⟩)
        (-eig g ⟨n-1,by omega⟩) ≤ (d:ℝ)-η) - (1-q)| ≤ r ∧
      |proportion D (fun g => eig g ⟨1,hn⟩ = (d:ℝ)) - q| ≤ r

end Audit.A4292s5
