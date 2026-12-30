import Mathlib
import Audit.A3138
import Audit.A3138s17

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3138s17

open Audit.A3138 Finset

private theorem primorial (n : ℕ) :
    (WParam n : ℝ) = ∏ p ∈ Nat.primesBelow (Nat.ceil (wParam n)), (p : ℝ) := by
  simp [WParam,Nat.primesBelow]

private theorem smaller {S T : Finset ℕ} (h : S ⊆ T) (hp : ∀ p ∈ T, Nat.Prime p) :
    (∏ p ∈ S, (p : ℝ)) ≤ ∏ p ∈ T, (p : ℝ) := by
  have aux : (∏ p ∈ S, p) ≤ ∏ p ∈ T, p :=
    Finset.prod_le_prod_of_subset_of_one_le h (fun p ht _ => (hp p ht).one_le)
  simpa only [Nat.cast_prod] using (Nat.cast_le (α := ℝ)).2 aux

theorem solution : Audit.A3138.claim_17 ↔ Audit.A3138s17.claim_1 := by
  classical
  constructor
  · intro h M hM ε hε
    obtain ⟨N,hN⟩ := h M hM ε hε
    refine ⟨N,?_⟩
    intro n hn F hp bound
    have hb (G : Finset ℕ) (hg : (↑G : Set ℕ) ⊆ ↑F) :
        (∏ p ∈ G, (p : ℝ)) ≤ M * (WParam n : ℝ)^M := by
      rw [primorial]
      exact (smaller (show G ⊆ F from fun _ h => hg h) hp).trans bound
    rw [abs_of_nonneg (by positivity)]
    exact hN n hn F hp hb F (Set.Subset.refl _)
  · intro h M hM ε hε
    obtain ⟨N,hN⟩ := h M hM ε hε
    refine ⟨N,?_⟩
    intro n hn P hp bound F hf
    have hb := bound F hf
    rw [primorial] at hb
    exact (le_abs_self _).trans (hN n hn F (fun p h => hp p (hf h)) hb)

end Sub.S3138s17
