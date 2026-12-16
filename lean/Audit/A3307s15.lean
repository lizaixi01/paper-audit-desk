import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3307s15

def FolnerSeq (Φ : ℕ → Finset ℕ) : Prop :=
  (∀ N, (Φ N).Nonempty) ∧
    ∀ m : ℕ, Filter.Tendsto
      (fun N => ((symmDiff ((Φ N).image (fun x => x + m)) (Φ N)).card : ℝ) / ((Φ N).card : ℝ))
      Filter.atTop (nhds 0)

def IsTrigPoly (a : ℕ → ℂ) : Prop :=
  ∃ J : ℕ, ∃ c : ℕ → ℂ, ∃ θ : ℕ → ℝ,
    (∀ j : ℕ, j < J → 0 ≤ θ j ∧ θ j < 1) ∧
    ∀ n : ℕ, a n = Finset.sum (Finset.range J)
      (fun j => c j * Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (θ j : ℂ)))

def InnerExists (Φ : ℕ → Finset ℕ) (a b : ℕ → ℂ) : Prop :=
  ∃ L : ℂ, Filter.Tendsto
    (fun N => (1 / ((Φ N).card : ℂ)) * Finset.sum (Φ N) (fun n => a n * starRingEnd ℂ (b n)))
    Filter.atTop (nhds L)

def claim_1 : Prop :=
  ∀ θ : ℝ, 0 < θ → θ < 1 → ∀ Φ : ℕ → Finset ℕ, FolnerSeq Φ →
    Filter.Tendsto
      (fun N => (1 / ((Φ N).card : ℂ)) * Finset.sum (Φ N)
        (fun n => Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (θ : ℂ))))
      Filter.atTop (nhds 0) ∧
    ∀ a b : ℕ → ℂ, IsTrigPoly a → IsTrigPoly b → InnerExists Φ a b

end Audit.A3307s15
