import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2515s6

open Complex

noncomputable def F (u : ℂ) (t : ℂ) : ℂ := 1 / (Complex.exp t - u)

noncomputable def Fpow (u : ℂ) (N : ℕ) (t : ℂ) : ℂ := (F u t) ^ N

noncomputable def Fderiv (u : ℂ) (k : ℕ) (t : ℂ) : ℂ := iteratedDeriv k (F u) t

noncomputable def H (u : ℂ) (n : ℕ) : ℂ :=
  (1 - u) * (iteratedDeriv n (fun t => 1 / (Complex.exp t - u)) 0)

noncomputable def Hhigher (u : ℂ) (N n : ℕ) (x : ℂ) : ℂ :=
  iteratedDeriv n (fun t => ((1 - u) / (Complex.exp t - u)) ^ N * Complex.exp (x * t)) 0

def claim_1 : Prop :=
  ∀ (u : ℂ) (hu : u ≠ 1) (hu0 : u ≠ 0) (N : ℕ) (hN : 1 ≤ N) (n : ℕ) (x : ℂ),
    Hhigher u N n x =
      (N : ℂ) * ((1 - u) / u) ^ (N - 1) *
        ∑ k ∈ Finset.range N,
          (1 / ((k + 1).factorial : ℂ)) *
            ∑ l ∈ (Finset.univ : Finset (Fin (k + 1) → Fin N)).filter
                (fun l => ∑ i, ((l i).val + 1) = N),
              (1 / ∏ i, (((l i).val + 1) : ℂ)) *
                ∑ m ∈ Finset.range (n + 1),
                  ((n.choose m : ℂ) * H u (m + k) * x ^ (n - m))

end Audit.A2515s6
