import Mathlib
import Audit.A1752
import Audit.A1752s1

set_option autoImplicit false

namespace Sub.S1752s1

theorem solution : Audit.A1752.claim_1 ↔ Audit.A1752s1.claim_1 := by
  constructor
  · intro hA
    exfalso
    obtain ⟨s, hs0, hs⟩ := hA (fun _ => 0) (fun _ => 0) (fun _ => 0) (by intro k; simp)
    obtain ⟨h1, h2⟩ := hs 0
    simp [Audit.A1752.productThrough] at h1
  · intro hB
    exfalso
    have hcon := hB (fun _ => 1) (fun _ => 0) (fun _ => 1)
      (fun n => if n = 0 then 1 else 0) (fun _ => 0)
      (by intro k; simp) (by simp)
      (by intro k; simp [Finset.prod_range_succ]) (by intro k; simp)
    have h0 := hcon 0
    simp at h0

end Sub.S1752s1
