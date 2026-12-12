import Mathlib

set_option autoImplicit false

namespace Audit.A2515s6

def stirling2FE : ℕ → ℕ → ℕ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 0
  | n + 1, k + 1 => (k + 1) * stirling2FE n (k + 1) + stirling2FE n k

noncomputable def HnumFE (u : ℂ) (n : ℕ) : ℂ :=
  ∑ k ∈ Finset.range (n + 1), (-1 : ℂ) ^ k * (Nat.factorial k : ℂ) * (stirling2FE n k : ℂ) / (1 - u) ^ k

noncomputable def compInvSumFE (k N : ℕ) : ℂ :=
  ∑ l ∈ (Fintype.piFinset (fun _ : Fin (k + 1) => Finset.Icc 1 N)).filter (fun l => ∑ i, l i = N), (∏ i, (l i : ℂ))⁻¹

noncomputable def HpolyOrdFE (N n : ℕ) (u x : ℂ) : ℂ :=
  ∑ l ∈ Fintype.piFinset (fun _ : Fin N => Finset.Icc 0 n),
    if ∑ i, l i ≤ n then
      ((Nat.factorial n : ℂ) / ((∏ i, (Nat.factorial (l i) : ℂ)) * (Nat.factorial (n - ∑ i, l i) : ℂ))) * (∏ i, HnumFE u (l i)) * x ^ (n - ∑ i, l i)
    else 0

def claim_1 : Prop :=
  ∀ (N : ℕ) (hN : 1 ≤ N) (n : ℕ) (u x : ℂ), u ≠ 1 →
    HpolyOrdFE N n u x =
      (N : ℂ) * ((1 - u) / u) ^ (N - 1) *
        ∑ k ∈ Finset.range N,
          ((Nat.factorial (k + 1) : ℂ))⁻¹ * compInvSumFE k N *
            ∑ m ∈ Finset.range (n + 1), (Nat.choose n m : ℂ) * HnumFE u (m + k) * x ^ (n - m)

end Audit.A2515s6
