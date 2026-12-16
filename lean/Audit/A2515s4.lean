import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2515s4

noncomputable def frobeniusEulerF (u : ℂ) (t : ℂ) : ℂ :=
  1 / (Complex.exp t - u)

noncomputable def frobeniusEulerFDeriv (u : ℂ) (k : ℕ) (t : ℂ) : ℂ :=
  iteratedDeriv k (frobeniusEulerF u) t

noncomputable def frobeniusEulerFDerivX (u : ℂ) (k : ℕ) (t x : ℂ) : ℂ :=
  frobeniusEulerFDeriv u k t * Complex.exp (t * x)

noncomputable def frobeniusEulerFPow (u : ℂ) (N : ℕ) (t x : ℂ) : ℂ :=
  (frobeniusEulerF u t) ^ N * Complex.exp (x * t)

noncomputable def frobeniusEulerTuples (p N : ℕ) : Finset (Fin p → ℕ) :=
  (Fintype.piFinset (fun _ : Fin p => Finset.range (N + 1))).filter
    (fun f => (∑ i : Fin p, f i) = N ∧ ∀ i : Fin p, 1 ≤ f i)

noncomputable def frobeniusEulerInnerSum (p N : ℕ) : ℂ :=
  ∑ f ∈ frobeniusEulerTuples p N, ∏ i : Fin p, ((f i : ℂ))⁻¹

def claim_1 : Prop :=
  ∀ (N : ℕ), 0 < N →
    ∀ (u : ℂ), u ≠ 1 →
      ∀ (t x : ℂ),
        frobeniusEulerFPow u N t x =
          ((N : ℂ) / u ^ (N - 1)) *
            ∑ k ∈ Finset.range (N + 1),
              (((k + 1).factorial : ℂ))⁻¹ *
                frobeniusEulerInnerSum (k + 1) N *
                  frobeniusEulerFDerivX u k t x

end Audit.A2515s4
