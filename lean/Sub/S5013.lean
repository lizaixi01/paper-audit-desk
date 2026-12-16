import Audit.A3957

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S5013

open Audit.A3957

lemma motionOf_maps {p1 p2 p3 p4 : ℂ}
    (hne : p1 ≠ p2) (hd : ‖p2 - p1‖ = ‖p4 - p3‖) :
    (motionOf p1 p2 p3 p4).1 p1 = p3 ∧
      (motionOf p1 p2 p3 p4).1 p2 = p4 := by
  have hcond : p2 ≠ p1 ∧ ‖p2 - p1‖ = ‖p4 - p3‖ := ⟨hne.symm, hd⟩
  rw [motionOf, dif_pos hcond]
  constructor
  · change ((p4 - p3) / (p2 - p1)) * p1 +
      (p3 - ((p4 - p3) / (p2 - p1)) * p1) = p3
    ring
  · change ((p4 - p3) / (p2 - p1)) * p2 +
      (p3 - ((p4 - p3) / (p2 - p1)) * p1) = p4
    field_simp [sub_ne_zero.mpr hne]
    ring

theorem prove_claim_2 : Audit.A3957.claim_2 := by
  intro P p1 p2 p3 p4 hp1 hp2 hp3 hp4 hd hne
  refine ⟨motionOf p1 p2 p3 p4, motionOf_maps hne hd, ?_⟩
  intro g hg
  obtain ⟨a, b, ha, hgfun⟩ := g.2
  have hcond : p2 ≠ p1 ∧ ‖p2 - p1‖ = ‖p4 - p3‖ := ⟨hne.symm, hd⟩
  have ha' : a = (p4 - p3) / (p2 - p1) := by
    apply (eq_div_iff (sub_ne_zero.mpr hne.symm)).mpr
    calc
      a * (p2 - p1) = (a * p2 + b) - (a * p1 + b) := by ring
      _ = g.1 p2 - g.1 p1 := by rw [hgfun p2, hgfun p1]
      _ = p4 - p3 := by rw [hg.2, hg.1]
  have hb : b = p3 - ((p4 - p3) / (p2 - p1)) * p1 := by
    have h := hg.1
    rw [hgfun p1, ha'] at h
    calc
      b = (((p4 - p3) / (p2 - p1)) * p1 + b) -
          ((p4 - p3) / (p2 - p1)) * p1 := by ring
      _ = p3 - ((p4 - p3) / (p2 - p1)) * p1 := by rw [h]
  rw [motionOf, dif_pos hcond]
  apply Subtype.ext
  funext z
  change g.1 z = ((p4 - p3) / (p2 - p1)) * z +
    (p3 - ((p4 - p3) / (p2 - p1)) * p1)
  rw [hgfun z, ha', hb]

end Sub.S5013
