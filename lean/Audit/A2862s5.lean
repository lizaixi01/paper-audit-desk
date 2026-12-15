import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2862s5

open Set

/-- The indicator vector `e_F` of a finite subset `F` of the ground set. -/
noncomputable def eSet (F : Finset ℕ) : ℕ → ℝ :=
  fun l => if l ∈ F then 1 else 0

/-- Membership of a point `x` in the cone spanned by `e_{F_j}`, `j < k`. -/
noncomputable def coneMem (k : ℕ) (F : ℕ → Finset ℕ) (x : ℕ → ℝ) : Prop :=
  ∃ c : ℕ → ℝ, (∀ j, j < k → 0 ≤ c j) ∧
    ∀ l, x l = ∑ j ∈ Finset.range k, c j * eSet (F j) l

/-- The minimum `l_j` of the flat `F_j`. -/
noncomputable def lOf (F : ℕ → Finset ℕ) (j : ℕ) : ℕ := sInf {l | l ∈ F j}

open Classical in
/-- The point `x` obtained by setting `x_l = v_{l_j}` for `l ∈ F_j \ F_{j-1}`. -/
noncomputable def xOf (F : ℕ → Finset ℕ) (v : ℕ → ℝ) : ℕ → ℝ :=
  fun l => if l ∈ ⋃ j : ℕ, (F j : Set ℕ) then v (sInf {j | l ∈ F j}) else 0

def claim_1 : Prop :=
  ∀ (k n : ℕ), 2 ≤ k →
    ∀ F : ℕ → Finset ℕ,
      (∀ j, j + 1 < k → F j ⊂ F (j + 1)) →
      (∀ j, j < k → (F j).Nonempty) →
      (∀ j, j + 1 < k → lOf F (j + 1) < lOf F j) →
      (∀ j, j < k → 0 < lOf F j) →
      ∀ v : ℕ → ℝ,
        (∀ m, v (m + 1) < v m) →
        coneMem k F (xOf F v) ∧
          ∀ l : ℕ,
            xOf F v l =
              (∑ j ∈ Finset.range (k - 2), (v (lOf F j) - v (lOf F (j + 1))) * eSet (F j) l) +
                (v (lOf F (k - 2)) - v k) * eSet (F (k - 2)) l +
                v (lOf F (k - 1)) * eSet (F (k - 1)) l

end Audit.A2862s5
