import Audit.A4033
import Audit.A4033s1

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S6146

open Finset Audit.A4033 Audit.A4033s1

theorem solution : Audit.A4033.claim_1 ↔ Audit.A4033s1.claim_1 := by
  have hs (i j : ℕ) (A : Finset ℕ) : paperSetShift i j A = moveS i j A :=
    (move_formula i j A).symm
  have hf (i j : ℕ) (F : Finset (Finset ℕ)) :
      paperFamilyShift i j F = F.image (pickMove i j F) := by
    simp only [paperFamilyShift, hs]
    rfl
  have hm (F : Finset (Finset ℕ)) : paperIntersecting F ↔ meetsFam F := by
    constructor
    · intro h A ha B hb
      obtain ⟨x, hx⟩ := h A ha B hb
      exact Finset.not_disjoint_iff.mpr ⟨x, mem_inter.mp hx⟩
    · intro h A ha B hb
      obtain ⟨x, hx, hy⟩ := Finset.not_disjoint_iff.mp (h ha hb)
      exact ⟨x, mem_inter.mpr ⟨hx, hy⟩⟩
  constructor
  · intro h n i j A F hi hj ha hF
    obtain ⟨hA, hFam⟩ := h n i hi j hj
    obtain ⟨he, hc, ht⟩ := hFam F (fun _ hb => mem_powerset.mp (hF hb))
    rw [hs, hf, ← he]
    exact ⟨hA A ha, hc, fun hI => (hm _).mpr (ht ((hm F).mp hI))⟩
  · intro h n i hi j hj
    -- Each conclusion is independent of the other input, so specialize it to ∅.
    constructor
    · intro A ha
      have hc := (h n i j A ∅ hi hj ha (Finset.empty_subset _)).1
      rw [hs] at hc
      exact hc
    · intro F hF
      have hsub : F ⊆ (Icc 1 n).powerset := fun _ hb => mem_powerset.mpr (hF _ hb)
      obtain ⟨hc, ht⟩ := (h n i j ∅ F hi hj (Finset.empty_subset _) hsub).2
      have he := move_image i j F
      rw [hf, ← he] at hc ht
      exact ⟨he, hc, fun hI => (hm _).mp (ht ((hm F).mpr hI))⟩

end Sub.S6146
