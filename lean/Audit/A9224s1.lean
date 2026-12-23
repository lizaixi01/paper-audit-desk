import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Multiset.Sort

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A9224s1

open scoped Classical

abbrev Draw42 (n d : ℕ) := Fin (d / 2) → Equiv.Perm (Fin n)

noncomputable def matrix42 {n d : ℕ} (σ : Draw42 n d) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => ∑ k, ((if σ k i = j then (1 : ℝ) else 0) +
    (if σ k j = i then (1 : ℝ) else 0))

noncomputable def eig42 {n d : ℕ} (σ : Draw42 n d) (i : ℕ) : ℝ :=
  (((matrix42 (d := d) σ).charpoly.roots.sort (· ≥ ·))[i]?).getD 0

noncomputable def prob42 {n d : ℕ} (E : Draw42 n d → Prop) : ℝ :=
  ((Finset.univ.filter E).card : ℝ) / Fintype.card (Draw42 n d)

-- Zero-based indexing, with multiplicity. The second eigenvalue requires n ≥ 2.
def claim_1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ d : ℕ, 0 < d → Even d →
    let ρ := Real.sqrt ((d : ℝ) - 1)
    let τ := ⌈(ρ + 1) / 2⌉₊ - 1
    let s := ⌊(ρ + 1) / 2⌋₊
    (∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n →
      1 - C / (n : ℝ)^τ ≤ prob42 (n := n) (d := d)
        (fun σ => ∀ i : ℕ, 1 ≤ i → i < n → |eig42 (d := d) σ i| ≤ 2*ρ + ε)) ∧
    (∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 2 ≤ n →
      c / (n : ℝ)^s ≤ prob42 (n := n) (d := d) (fun σ => 2*ρ < eig42 (d := d) σ 1))

end Audit.A9224s1
