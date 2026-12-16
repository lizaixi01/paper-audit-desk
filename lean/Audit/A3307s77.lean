import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3307s77

def symDiffCard (A B : Finset ℕ) : ℕ := (A \ B).card + (B \ A).card

def IsFolner (Φ : ℕ → Finset ℕ) : Prop :=
  (∀ N, 0 < (Φ N).card) ∧
  ∀ m : ℕ, Filter.Tendsto (fun N =>
    (↑(symDiffCard ((Φ N).image (fun n => n + m)) (Φ N)) : ℝ) / (↑((Φ N).card : ℕ) : ℝ))
    Filter.atTop (nhds 0)

def InLp2 (Φ : ℕ → Finset ℕ) (f : ℕ → ℂ) : Prop :=
  ∃ C : ℝ, ∀ᶠ N in Filter.atTop,
    (↑((Φ N).sum (fun n => ‖f n‖ ^ 2)) : ℝ) / (↑((Φ N).card : ℕ) : ℝ) ≤ C

def InnerProdExists (Φ : ℕ → Finset ℕ) (f h : ℕ → ℂ) : Prop :=
  ∃ L : ℂ, Filter.Tendsto (fun N =>
    (∑ n ∈ Φ N, f n * star (h n)) / (↑((Φ N).card : ℕ) : ℂ))
    Filter.atTop (nhds L)

def claim_1 : Prop :=
  ∃ (Φ : ℕ → Finset ℕ) (f h : ℕ → ℂ),
    IsFolner Φ ∧ InLp2 Φ f ∧ InLp2 Φ h ∧ ¬ InnerProdExists Φ f h

end Audit.A3307s77
