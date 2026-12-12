import Mathlib

set_option autoImplicit false

namespace Audit.A2515s5

def S2 : ℕ → ℕ → ℕ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 0
  | n + 1, k + 1 => (k + 1) * S2 n (k + 1) + S2 n k

noncomputable def HFE (n : ℕ) (u : ℂ) : ℂ :=
  ∑ j ∈ Finset.range (n + 1), (-1) ^ j * (Nat.factorial j : ℂ) * (S2 n j : ℂ) / (1 - u) ^ j

noncomputable def multiCoeff {N : ℕ} (n : ℕ) (f : Fin N → ℕ) : ℂ :=
  (Nat.factorial n : ℂ) / ∏ i, (Nat.factorial (f i) : ℂ)

def modLast {N : ℕ} (l : Fin N → ℕ) : Fin N → ℕ :=
  fun i => if (i : ℕ) = N - 1 then Nat.factorial (l i) else l i

def claim_1 : Prop :=
  ∀ (u : ℂ) (N n : ℕ), u ≠ 1 → u ≠ 0 → 1 ≤ N →
    (∑ l ∈ Finset.filter (fun l : Fin N → ℕ => ∑ i, l i = n)
      (Fintype.piFinset fun _ => Finset.range (n + 1)),
        multiCoeff n (modLast l) * ∏ i, HFE (l i) u)
    =
    (N : ℂ) * ((1 - u) / u) ^ (N - 1) *
      ∑ k ∈ Finset.range N, (1 / (Nat.factorial (k + 1) : ℂ)) *
        ∑ l ∈ Finset.filter
          (fun l : Fin (k + 1) → ℕ => (∑ i, l i = N) ∧ ∀ i, l i ≠ 0)
          (Fintype.piFinset fun _ => Finset.range (N + 1)),
          HFE (n + k) u / ∏ i, (l i : ℂ)

end Audit.A2515s5
