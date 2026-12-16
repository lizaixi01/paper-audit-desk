import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3307s11

def isFolnerSeq (Φ : ℕ → Finset ℕ) : Prop :=
  (∀ N : ℕ, (Φ N).Nonempty) ∧
    ∀ m : ℕ,
      Filter.Tendsto
        (fun N =>
          ((((Φ N).image (fun n => n + m) \ Φ N) ∪
            (Φ N \ (Φ N).image (fun n => n + m))).card : ℝ) /
            ((Φ N).card : ℝ))
        Filter.atTop (nhds (0 : ℝ))

noncomputable def besNorm (Φ : ℕ → Finset ℕ) (f : ℕ → ℂ) : ENNReal :=
  (Filter.limsup
    (fun N => ENNReal.ofReal ((∑ n ∈ Φ N, ‖f n‖ ^ 2) / ((Φ N).card : ℝ)))
    Filter.atTop) ^ ((1 : ℝ) / 2)

def claim_1 : Prop :=
  ∀ (Φ : ℕ → Finset ℕ),
    isFolnerSeq Φ →
      ∀ (fSeq : ℕ → ℕ → ℂ),
        (∀ j : ℕ, besNorm Φ (fSeq j) < ⊤) →
        (∀ ε : ℝ, 0 < ε →
          ∃ N : ℕ, ∀ j k : ℕ, N ≤ j → N ≤ k →
            besNorm Φ (fun n => fSeq k n - fSeq j n) ≤ ENNReal.ofReal ε) →
        ∃ (σ : ℕ → ℕ),
          StrictMono σ ∧
            ∃ (f : ℕ → ℂ),
              besNorm (Φ ∘ σ) f < ⊤ ∧
              Filter.Tendsto (fun j => besNorm (Φ ∘ σ) (fun n => f n - fSeq j n))
                Filter.atTop (nhds (0 : ENNReal)) ∧
              (∀ (a b : ℝ), a ≤ b →
                (∀ j n : ℕ, ∃ x ∈ Set.Icc a b, fSeq j n = (x : ℂ)) →
                ∀ n : ℕ, ∃ x ∈ Set.Icc a b, f n = (x : ℂ))

end Audit.A3307s11
