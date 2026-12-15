import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2515s5

noncomputable def frobEulerNum (u : ℂ) (n : ℕ) : ℂ :=
  ∑ m ∈ Finset.range (n + 1),
    (-1 : ℂ) ^ m *
      (∑ j ∈ Finset.range (m + 1),
        (m.choose j : ℂ) * (-1 : ℂ) ^ (m - j) * (j : ℂ) ^ n) /
      (1 - u) ^ m

noncomputable def printedMultinomial (N n : ℕ) (l : Fin N → ℕ) : ℂ :=
  (n.factorial : ℂ) /
    ∏ i : Fin N,
      (if i.val + 1 = N then ((l i).factorial).factorial else (l i).factorial : ℂ)

def claim_1 : Prop :=
  ∀ (N n : ℕ) (u : ℂ), u ≠ 1 → u ≠ 0 → 0 < N →
    (∑ l ∈ Fintype.piFinset (fun _ : Fin N => Finset.range (n + 1)),
      if (∑ i : Fin N, l i) = n then
        printedMultinomial N n l * ∏ i : Fin N, frobEulerNum u (l i)
      else 0) =
    (N : ℂ) * ((1 - u) / u) ^ (N - 1) *
      ∑ k ∈ Finset.range N,
        (1 / ((k + 1).factorial : ℂ)) *
          (∑ l ∈ Fintype.piFinset (fun _ : Fin (k + 1) => Finset.range (N + 1)),
            if (∑ i : Fin (k + 1), l i) = N ∧ (∀ i : Fin (k + 1), 1 ≤ l i) then
              frobEulerNum u (n + k) / ∏ i : Fin (k + 1), (l i : ℂ)
            else 0)

end Audit.A2515s5
