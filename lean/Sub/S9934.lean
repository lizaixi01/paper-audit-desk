import Mathlib
import Audit.A4250

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9934

theorem motion_injective (g : Audit.A4250.Mot) : Function.Injective g.1 := by
  obtain ⟨a, b, ha, hf⟩ := g.2
  have ha0 : a ≠ 0 := by
    intro h0
    rw [h0] at ha
    simp at ha
  intro x y hxy
  have h1 : a * x + b = a * y + b := by rw [← hf, ← hf]; exact hxy
  exact mul_left_cancel₀ ha0 (add_right_cancel h1)

theorem prove_claim_9 : Audit.A4250.claim_9 := by
  classical
  intro P g k
  have hcard : Audit.A4250.overlapCard P g = Audit.A4250.curveIncidence P g := by
    unfold Audit.A4250.overlapCard Audit.A4250.curveIncidence Audit.A4250.motionImage
    refine Eq.symm (Finset.card_bij (fun (p : ℂ × ℂ) _ => p.2) ?_ ?_ ?_)
    · intro p hp
      have hpp := Finset.mem_product.1 (Finset.mem_filter.1 hp).1
      exact Finset.mem_inter.2 ⟨hpp.2, Finset.mem_image.2 ⟨p.1, hpp.1, (Finset.mem_filter.1 hp).2⟩⟩
    · intro p hp q hq hpq
      have hp2 : g.1 p.1 = p.2 := (Finset.mem_filter.1 hp).2
      have hq2 : g.1 q.1 = q.2 := (Finset.mem_filter.1 hq).2
      exact Prod.ext_iff.2 ⟨motion_injective g (hp2.trans (hpq.trans hq2.symm)), hpq⟩
    · intro r hr
      obtain ⟨q, hq, hgr⟩ := Finset.mem_image.1 (Finset.mem_inter.1 hr).2
      exact ⟨(q, r), Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hq, (Finset.mem_inter.1 hr).1⟩, hgr⟩, rfl⟩
  rw [hcard]

end Sub.S9934
