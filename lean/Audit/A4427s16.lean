import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4427s16

open Finset
open scoped Classical

abbrev Tosses (k : ℕ) := Fin (2*k) → Bool

noncomputable def countOnes {k : ℕ} (u : Tosses k) : ℝ :=
  ((univ.filter fun j => u j = true).card : ℝ)

def initial {k r : ℕ} (h : r ≤ k) (u : Tosses k) (w : Fin r → Bool) : Prop :=
  ∀ i : Fin r, u ⟨i.val, by omega⟩ = w i

noncomputable def chance {k r : ℕ} (h : r ≤ k) (w : Fin r → Bool) (E : Tosses k → Prop) : ℝ :=
  let fiber := univ.filter (fun u : Tosses k => initial h u w)
  ((fiber.filter E).card : ℝ) / fiber.card

def claim_1 : Prop :=
  ∃ c d : ℝ, 0 < c ∧ c < 1 ∧ 0 < d ∧ d < 1 ∧
  ∀ k r : ℕ, 0 < k → ∀ h : r ≤ k,
    let a : ℝ := ⌈Real.sqrt k / 2⌉₊
    let good := univ.filter (fun w : Fin r → Bool =>
      c ≤ chance h w (fun u => a ≤ countOnes u - k) ∧
      c ≤ chance h w (fun u => a ≤ k - countOnes u) ∧
      c ≤ chance h w (fun u => a ≤ |countOnes u - k|))
    d ≤ (good.card : ℝ) / Fintype.card (Fin r → Bool)

end Audit.A4427s16
