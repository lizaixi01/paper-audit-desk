import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2862s5

open Classical

structure Matroid where
  r : Finset ℕ → ℕ
  r_le : ∀ s, r s ≤ s.card
  r_mono : ∀ s t, s ⊆ t → r s ≤ r t
  r_submod : ∀ s t, r (s ∩ t) + r (s ∪ t) ≤ r s + r t

def Flat (M : Matroid) (E : Finset ℕ) (F : Finset ℕ) : Prop :=
  F ⊆ E ∧ ∀ e ∈ E, e ∉ F → M.r F < M.r (insert e F)

-- e_I in N_R, where e_1,...,e_n are standard basis vectors and e_0 = (-1,...,-1)
def eOf (n : ℕ) (I : Finset ℕ) : Fin n → ℝ :=
  fun l => (if (l.val + 1) ∈ I then 1 else 0) - (if 0 ∈ I then 1 else 0)

-- l_j = min(F_j)
def lOf (F : ℕ → Finset ℕ) (j : ℕ) : ℕ := (F j).min.getD 0

-- the cone σ_F spanned by e_{F_1}, ..., e_{F_k} with nonnegative coefficients
def coneFlag (n k : ℕ) (F : ℕ → Finset ℕ) : Set (Fin n → ℝ) :=
  {x | ∃ t : ℕ → ℝ, (∀ j, 1 ≤ j → j ≤ k → 0 ≤ t j) ∧
    x = ∑ j ∈ Finset.Icc 1 k, t j • eOf n (F j)}

-- the point x with x_l = v_{l_j} for l ∈ F_j \ F_{j-1}, j = 1,...,k (F_0 = ∅), zero otherwise
noncomputable def xOf (n k : ℕ) (F : ℕ → Finset ℕ) (v : ℕ → ℝ) : Fin n → ℝ :=
  fun l => if h : ∃ j, 1 ≤ j ∧ j ≤ k ∧ (l.val + 1) ∈ F j ∧
                       (j = 1 ∨ (l.val + 1) ∉ F (j-1)) then
    v (lOf F h.choose) else 0

def claim_1 : Prop := ∀ (n k : ℕ) (M : Matroid) (F : ℕ → Finset ℕ) (v : ℕ → ℝ),
  -- 𝓕 = {∅ ⊊ F_1 ⊊ ⋯ ⊊ F_k} is a k-step flag of proper flats of M on E = {0,...,n}
  (∀ j, 1 ≤ j → j ≤ k →
      Flat M (Finset.range (n+1)) (F j) ∧ F j ⊂ Finset.range (n+1)) ∧
  F 1 ≠ ∅ ∧
  (∀ j, 1 ≤ j → j < k → F j ⊂ F (j+1)) ∧
  -- l_1 > l_2 > ⋯ > l_k > 0
  (∀ j, 1 ≤ j → j < k → lOf F (j+1) < lOf F j) ∧
  0 < lOf F k ∧
  -- v_{l_j} is an increasing sequence
  (∀ j, 1 ≤ j → j < k → v (lOf F j) < v (lOf F (j+1))) →
  xOf n k F v ∈ coneFlag n k F ∧
  xOf n k F v =
    (∑ j ∈ Finset.Ico 1 (k-1), (v (lOf F j) - v (lOf F (j+1))) • eOf n (F j))
      + (v (lOf F (k-1)) - v k) • eOf n (F (k-1))
      + (v (lOf F k)) • eOf n (F k)

end Audit.A2862s5
