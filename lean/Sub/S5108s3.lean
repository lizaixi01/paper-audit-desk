import Mathlib
import Audit.A5108
import Audit.A5108s3

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S5108s3

open Audit.A5108 Audit.A5108s3

set_option maxHeartbeats 100000 in
theorem printed_bridge (m : ℕ) : printedAnd m = (printedFunction : Assignment m → Bool) := by
  classical
  funext H
  have he : (∀ r, pairAlone H r) ↔ ∀ r, rowPair H r := Iff.rfl
  unfold printedAnd printedFunction
  by_cases h : ∀ r, rowPair H r
  · have h' : ∀ r, pairAlone H r := he.mpr h
    simp [h,h']
  · have h' : ¬ ∀ r, pairAlone H r := fun hh => h (he.mp hh)
    simp [h,h']

set_option maxHeartbeats 100000 in
theorem sensitivity_bridge (m : ℕ) : sMax (printedAnd m) = maxSensitivity m := by
  rw [printed_bridge]
  unfold sMax maxSensitivity singles
  rfl

set_option maxHeartbeats 100000 in
theorem packing_bridge (m : ℕ) (H : Assignment m) (D : Finset (Finset (Positions m))) :
    packing printedFunction H D ↔
      (∀ B ∈ D, printedFunction (toggleBlock H B) ≠ printedFunction H) ∧
      (∀ B ∈ D, ∀ C ∈ D, B ≠ C → Disjoint B C) := Iff.rfl

set_option maxHeartbeats 100000 in
theorem bs_bridge (m : ℕ) : bMax (printedAnd m) = maxBlockSensitivity m := by
  classical
  rw [printed_bridge]
  unfold bMax maxBlockSensitivity bAt
  simp only [packing_bridge]

set_option maxHeartbeats 100000 in
theorem solution : Audit.A5108.claim_3 ↔ Audit.A5108s3.claim_1 := by
  unfold Audit.A5108.claim_3 Audit.A5108s3.claim_1
  constructor
  · intro h m hm
    have hn : Even (m^2) := (Nat.even_pow).mpr ⟨hm,by norm_num⟩
    have he := h (m^2) hn m rfl
    dsimp only at he
    rwa [sensitivity_bridge,bs_bridge] at he
  · intro h n hn m he
    subst n
    dsimp only
    rw [sensitivity_bridge,bs_bridge]
    exact h m ((Nat.even_pow).mp hn).1

end Sub.S5108s3
