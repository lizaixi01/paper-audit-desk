import Audit.A3525
import Audit.A3525s15

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3525s15

theorem progression_eq {G : Type} [AddCommGroup G] [DecidableEq G] {r : ℕ}
    (M : Fin r → ℤ) (v : Fin r → G) :
    Audit.A3525.gapSet 0 M v = Audit.A3525s15.progression M v := by
  unfold Audit.A3525.gapSet Audit.A3525s15.progression
  apply Finset.image_congr
  intro m _
  exact zero_add _

set_option maxHeartbeats 100000 in
set_option maxHeartbeats 100000 in
theorem solution : Audit.A3525.claim_15 ↔ Audit.A3525s15.claim_1 := by
  unfold Audit.A3525.claim_15 Audit.A3525s15.claim_1
  constructor
  · rintro ⟨C,h⟩
    refine ⟨C,?_⟩
    intro G _ _ d M v hd hord
    rw [← progression_eq M v] at hord ⊢
    obtain ⟨r,N,w,hr,hproper,hsub,hcard⟩ := h G d hd M v hord
    refine ⟨r,N,w,hproper,hr,?_⟩
    rw [← progression_eq N w]
    exact ⟨hsub,hcard⟩
  · rintro ⟨C,h⟩
    refine ⟨C,?_⟩
    intro G _ _ d hd M v hord
    rw [progression_eq M v] at hord ⊢
    obtain ⟨r,N,w,hproper,hr,hsub,hcard⟩ := h G d M v hd hord
    refine ⟨r,N,w,hr,hproper,?_⟩
    rw [progression_eq N w]
    exact ⟨hsub,hcard⟩

end Sub.S3525s15
