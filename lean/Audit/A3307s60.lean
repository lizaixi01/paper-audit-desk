import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3307s60

open Filter
open scoped ENNReal Topology

def folnerOnNat (F : ℕ → Finset ℕ) : Prop :=
  (∀ i, (F i).Nonempty) ∧ ∀ t : ℕ,
    Tendsto (fun i =>
      let K := (F i).image (fun x => x + t)
      ((((K \ F i) ∪ (F i \ K)).card : ℕ) : ℝ) / ((F i).card : ℝ))
      atTop (𝓝 0)

noncomputable def besicovitch (f : ℕ → ℂ) (F : ℕ → Finset ℕ) : ℝ≥0∞ :=
  (limsup (fun i => (∑ x ∈ F i, (‖f x‖₊ : ℝ≥0∞) ^ 2) / ((F i).card : ℝ≥0∞)) atTop)
    ^ (1 / 2 : ℝ)

def claim_1 : Prop :=
  ∀ (F : ℕ → Finset ℕ) (f : ℕ → ℂ), folnerOnNat F → besicovitch f F < ⊤ →
    ∃ a : ℕ → ℕ, StrictMono a ∧
      ∀ b : ℕ → ℕ, StrictMono b → besicovitch f (F ∘ a ∘ b) = besicovitch f F

end Audit.A3307s60
