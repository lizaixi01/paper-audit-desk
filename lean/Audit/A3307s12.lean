import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3307s12

def isFolner (Φ : ℕ → Finset ℕ) : Prop :=
  (∀ N, (Φ N).Nonempty) ∧
  ∀ m : ℕ, Filter.Tendsto
    (fun N =>
      let S := Φ N
      let T := S.image (fun n => n + m)
      (((T \ S) ∪ (S \ T)).card : ℝ) / (S.card : ℝ))
    Filter.atTop (nhds 0)

noncomputable def avgSq (Φ : ℕ → Finset ℕ) (f : ℕ → ℂ) (N : ℕ) : ℝ :=
  Finset.sum (Φ N) (fun n => ‖f n‖ ^ 2) / ((Φ N).card : ℝ)

def memL2 (Φ : ℕ → Finset ℕ) (f : ℕ → ℂ) : Prop :=
  ∃ C : ℝ, Filter.Eventually (fun N => avgSq Φ f N ≤ C) Filter.atTop

noncomputable def l2Norm (Φ : ℕ → Finset ℕ) (f : ℕ → ℂ) : ℝ :=
  Real.sqrt (Filter.limsup (avgSq Φ f) Filter.atTop)

def claim_1 : Prop :=
  ∀ (Φ : ℕ → Finset ℕ), isFolner Φ → (∀ N : ℕ, Φ N ⊆ Φ (N + 1)) →
  ∀ (f : ℕ → ℕ → ℂ), (∀ j : ℕ, memL2 Φ (f j)) →
  (∀ ε : ℝ, 0 < ε → ∃ M : ℕ, ∀ j k : ℕ, M ≤ j → M ≤ k →
    l2Norm Φ (fun n => f k n - f j n) ≤ ε) →
  ∃ g : ℕ → ℂ, memL2 Φ g ∧
    Filter.Tendsto (fun j => l2Norm Φ (fun n => g n - f j n)) Filter.atTop (nhds 0)

end Audit.A3307s12
