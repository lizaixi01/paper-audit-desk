import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2515s8

noncomputable def frobeniusEulerNum (u : ℂ) (n : ℕ) : ℂ :=
  iteratedDeriv n (fun t : ℂ => (1 - u) / (Complex.exp t - u)) 0

noncomputable def frobeniusEulerPolyOrder (N : ℕ) (u x : ℂ) (n : ℕ) : ℂ :=
  iteratedDeriv n (fun t : ℂ => ((1 - u) / (Complex.exp t - u)) ^ N * Complex.exp (x * t)) 0

def claim_1 : Prop :=
  ∀ (N n : ℕ) (u x : ℂ), 0 < N → u ≠ 1 →
    frobeniusEulerPolyOrder N u x n =
      ∑ f ∈ (Fintype.piFinset (fun _ : Fin (N + 1) => Finset.range (n + 1))).filter
        (fun f => (∑ i : Fin (N + 1), f i) = n),
        (Nat.multinomial Finset.univ f : ℂ) *
          (∏ i : Fin N, frobeniusEulerNum u (f i.castSucc)) *
          x ^ (f (Fin.last N))

end Audit.A2515s8
