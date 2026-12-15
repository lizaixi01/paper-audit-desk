import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2400s1

noncomputable def subdivRadius (a b : Nat) : ℝ :=
  let n := a + b + 1
  let M : Fin n → Fin n → ℝ := fun i j =>
    let ii := (i : Nat); let jj := (j : Nat)
    if (ii < a ∧ a ≤ jj ∧ jj < a + b ∧ ¬(ii = 0 ∧ jj = a)) ∨
       (jj < a ∧ a ≤ ii ∧ ii < a + b ∧ ¬(jj = 0 ∧ ii = a)) ∨
       (ii = 0 ∧ jj = a + b) ∨ (jj = 0 ∧ ii = a + b) ∨
       (ii = a ∧ jj = a + b) ∨ (jj = a ∧ ii = a + b)
    then (1 : ℝ) else (0 : ℝ)
  sSup {q : ℝ | ∃ x : Fin n → ℝ,
    (∑ i, (x i) ^ 2 = 1) ∧ q = ∑ i, ∑ j, M i j * x i * x j}

def claim_1 : Prop :=
  ∀ n s t : Nat,
    t ≥ s ∧ s ≥ 1 ∧ s + t = n - 5 →
      subdivRadius ((n - 1) / 2) (n / 2) ≥ subdivRadius (s + 2) (t + 2) ∧
      (subdivRadius ((n - 1) / 2) (n / 2) = subdivRadius (s + 2) (t + 2) ↔
        s = (n - 1) / 2 ∧ t = n / 2)

end Audit.A2400s1
