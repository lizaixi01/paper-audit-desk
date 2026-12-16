import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2515s1

noncomputable def genFE (u : ℂ) (t : ℂ) : ℂ :=
  (1 - u) / (Complex.exp t - u)

noncomputable def Hnum (n : ℕ) (u : ℂ) : ℂ :=
  iteratedDeriv n (genFE u) 0

noncomputable def Hord (N n : ℕ) (u : ℂ) : ℂ :=
  iteratedDeriv n (fun t => (genFE u t) ^ N) 0

def innerTuples (m N : ℕ) : Finset (Fin m → ℕ) :=
  Finset.filter (fun l => (∀ i, 1 ≤ l i) ∧ ∑ i, l i = N)
    (Fintype.piFinset (fun _ => Finset.range (N + 1)))

def claim_1 : Prop :=
  ∀ (N n : ℕ) (u : ℂ), 0 < N → u ≠ 1 → u ≠ 0 →
    Hord N n u =
      (N : ℂ) * ((1 - u) / u) ^ (N - 1) *
        ∑ k ∈ Finset.range N,
          (1 / (Nat.factorial (k + 1) : ℂ)) *
            ∑ l ∈ innerTuples (k + 1) N,
              Hnum (n + k) u / ∏ i, (l i : ℂ)

end Audit.A2515s1
