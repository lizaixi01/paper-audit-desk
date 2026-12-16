import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4292s1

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
  ∀ ε : ℝ, 0 < ε → ∀ d : ℕ, 0 < d → Even d →
    let a := (Real.sqrt ((d:ℝ)-1) + 1) / 2
    let τ := ⌈a⌉₊ - 1
    let s : ℕ := ⌊a⌋₊
    ∃ c c' : ℝ, 0 < c' ∧ ∀ n : ℕ, ∀ hn : 2 ≤ n,
      let D := (univ : Finset (Draw n d))
      proportion D (fun g => ∀ i : Fin n, 0 < i.val →
        |eig g i| ≤ 2 * Real.sqrt ((d:ℝ)-1) + ε) ≥ 1 - c / (n:ℝ)^τ ∧
      proportion D (fun g => eig g ⟨1,hn⟩ > 2 * Real.sqrt ((d:ℝ)-1)) ≥ c' / (n:ℝ)^s

end Audit.A4292s1
