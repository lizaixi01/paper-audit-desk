import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3307s12

def folnerSeq (Phi : ℕ → Finset ℕ) : Prop :=
  (∀ N : ℕ, (Phi N).Nonempty) ∧
  ∀ m : ℕ,
    Filter.Tendsto
      (fun N : ℕ =>
        ((((Phi N).image (fun x : ℕ => x + m) \ Phi N) ∪
          (Phi N \ (Phi N).image (fun x : ℕ => x + m))).card : ℝ) /
        ((Phi N).card : ℝ))
      Filter.atTop
      (nhds 0)

noncomputable def avgSq (Phi : ℕ → Finset ℕ) (f : ℕ → ℂ) (N : ℕ) : ℝ :=
  ((Phi N).sum fun n : ℕ => ‖f n‖ ^ 2) / ((Phi N).card : ℝ)

noncomputable def besicovitchSeminorm (Phi : ℕ → Finset ℕ) (f : ℕ → ℂ) : ℝ :=
  Real.sqrt (Filter.limsup (fun N : ℕ => avgSq Phi f N) Filter.atTop)

def inLp2 (Phi : ℕ → Finset ℕ) (f : ℕ → ℂ) : Prop :=
  BddAbove (Set.range fun N : ℕ => avgSq Phi f N)

def cauchyBesi (Phi : ℕ → Finset ℕ) (u : ℕ → ℕ → ℂ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ j k : ℕ, N₀ ≤ j → N₀ ≤ k →
    besicovitchSeminorm Phi (fun n : ℕ => u k n - u j n) ≤ ε

def convergesBesi (Phi : ℕ → Finset ℕ) (u : ℕ → ℕ → ℂ) (f : ℕ → ℂ) : Prop :=
  Filter.Tendsto
    (fun j : ℕ => besicovitchSeminorm Phi (fun n : ℕ => f n - u j n))
    Filter.atTop
    (nhds 0)

def claim_1 : Prop :=
  ∀ Phi : ℕ → Finset ℕ,
    folnerSeq Phi →
    (∀ N : ℕ, Phi N ⊆ Phi (N + 1)) →
    ∀ u : ℕ → ℕ → ℂ,
      (∀ k : ℕ, inLp2 Phi (u k)) →
      cauchyBesi Phi u →
      ∃ f : ℕ → ℂ, inLp2 Phi f ∧ convergesBesi Phi u f

end Audit.A3307s12
