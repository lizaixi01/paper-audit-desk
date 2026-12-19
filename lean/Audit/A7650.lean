import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A7650

/-- A family has at most three different sizes. -/
def size3 {n : Nat} (F : Finset (Finset (Fin n))) : Prop :=
  (F.image Finset.card).card ≤ 3

/-- Four sets form a Q2 diamond: a is below b and c, b and c are below d,
and the two middle sets b and c are incomparable. -/
def isQ2 {n : Nat} (a b c d : Finset (Fin n)) : Prop :=
  a ⊂ b ∧ a ⊂ c ∧ b ⊂ d ∧ c ⊂ d ∧ ¬ b ⊆ c ∧ ¬ c ⊆ b

/-- Q2-free: the family contains no subposet isomorphic to Q2, the
2-dimensional Boolean lattice (no diamond with incomparable middle sets). -/
def q2Free {n : Nat} (F : Finset (Finset (Fin n))) : Prop :=
  ∀ a ∈ F, ∀ b ∈ F, ∀ c ∈ F, ∀ d ∈ F, ¬ isQ2 a b c d

/-- Largest size of a Q2-free family of subsets of [n] having at most
three different sizes. -/
noncomputable def maxCard3 (n : Nat) : Nat := by
  classical
  exact (Finset.univ.filter fun F : Finset (Finset (Fin n)) => size3 F ∧ q2Free F).sup Finset.card

/-- Theorem 3: the largest Q2-free family of subsets of [n] having at most
three different sizes has at most 2.15121 N members,
where N = C(n, floor(n / 2)). -/
def claim_4 : Prop :=
  ∀ n : Nat, (maxCard3 n : ℝ) ≤ 2.15121 * (n.choose (n / 2) : ℝ)

end Audit.A7650
