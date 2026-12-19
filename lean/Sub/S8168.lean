import Mathlib.Data.Finset.Range
import Audit.A1932

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8168

open Audit.A1932

open Finset

private lemma pairs_le_cover (m : ℕ) (c : Finset ℕ) (h : pathCover m c) :
    m / 2 ≤ c.card := by
  have hs : range (m / 2) ⊆ c.image (fun a => a / 2) := by
    intro j hj
    have := mem_range.mp hj
    rcases h (2*j) (by omega) with hm | hm
    · exact mem_image.mpr ⟨2*j,hm,by omega⟩
    · exact mem_image.mpr ⟨2*j+1,hm,by omega⟩
  simpa only [card_range] using (card_le_card hs).trans card_image_le

theorem prove_claim_1 : Audit.A1932.claim_1 := by
  intro l m c h
  refine ⟨sum_le_sum fun i _ => pairs_le_cover (m i) (c i) (h i),?_⟩
  rw [mul_sum]
  exact sum_le_sum fun i _ => by omega

end Sub.S8168
