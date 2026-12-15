import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2515s6

def stirling2Nat : ℕ → ℕ → ℕ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 0
  | n + 1, k + 1 => k * stirling2Nat n k + stirling2Nat n (k + 1)

noncomputable def frobEulerNum (u : ℂ) (n : ℕ) : ℂ :=
  ∑ k ∈ Finset.range (n + 1), (stirling2Nat n k : ℂ) * (Nat.factorial k : ℂ) * (-1 : ℂ) ^ k * ((1 - u) ^ k)⁻¹

noncomputable def eulerNumOrder : ℕ → ℂ → ℕ → ℂ
  | 0, _, n => if n = 0 then 1 else 0
  | N + 1, u, n => ∑ i ∈ Finset.range (n + 1), (Nat.choose n i : ℂ) * eulerNumOrder N u i * frobEulerNum u (n - i)

noncomputable def frobEulerPolyOrder (N n : ℕ) (x u : ℂ) : ℂ :=
  ∑ l ∈ Finset.range (n + 1), (Nat.choose n l : ℂ) * x ^ (n - l) * eulerNumOrder N u l

noncomputable def compInvSum : ℕ → ℕ → ℂ
  | 0, N => (N : ℂ)⁻¹
  | k + 1, N => ∑ l ∈ Finset.range (N + 1), (l : ℂ)⁻¹ * compInvSum k (N - l)

def claim_1 : Prop :=
  ∀ (N n : ℕ) (u x : ℂ), 0 < N → u ≠ 1 → u ≠ 0 →
    frobEulerPolyOrder N n x u =
      (N : ℂ) * ((1 - u) / u) ^ (N - 1) *
        ∑ k ∈ Finset.range N, (Nat.factorial (k + 1) : ℂ)⁻¹ * compInvSum k N *
          (∑ m ∈ Finset.range (n + 1), (Nat.choose n m : ℂ) * frobEulerNum u (m + k) * x ^ (n - m))

end Audit.A2515s6
