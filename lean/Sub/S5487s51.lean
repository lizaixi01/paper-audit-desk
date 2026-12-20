import Mathlib
import Audit.A5487
import Audit.A5487s51

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S5487s51

-- Revalidation of the structural proof in Sub.S8517 originally submitted by ysuny1172.
open Audit.A5487
open Set Filter Topology
open scoped ENNReal
open Audit.A5487s51 (distLaw)

theorem dist (f : ℝ≥0∞ → U) : DCond f ↔ distLaw f := by
  constructor
  · rintro ⟨u,a,b,g⟩
    exact ⟨a,b,u,fun i h => g i h.1 h.2⟩
  rintro ⟨a,b,u,g⟩
  exact ⟨u,a,b,fun i p q => g i ⟨p,q⟩⟩

set_option maxHeartbeats 100000 in
theorem solution : Audit.A5487.claim_51 ↔ Audit.A5487s51.claim_1 := by
  constructor
  · intro h
    obtain ⟨F,c,d,m⟩ := h ⊥
    refine ⟨F,(dist _).mp F.property,fun x p => (c x p).continuousWithinAt,?_⟩
    intro x b
    rcases eq_or_ne x 0 with rfl|p
    · exact F.zero
    rcases le_or_gt x 1 with i|i
    · exact d x (pos_iff_ne_zero.mpr p) i
    rw [m x i b,embed_zero,zero_mul]
    exact clip_z
  rintro ⟨f,w,c,z⟩ a
  rcases eq_or_lt_of_le (bot_le : (⊥ : U) ≤ a) with rfl|p
  · let F : Ddf := ⟨f,(dist _).mpr w⟩
    refine ⟨F,fun x u => c.continuousAt (isOpen_Ioi.mem_nhds u),
      fun x _ j => z _ (j.trans_lt ENNReal.one_lt_top),?_⟩
    intro x _ b
    rw [embed_zero,zero_mul,clip_z]
    exact z x b
  refine ⟨testD p,test_pos p,fun _ i j => test_flat p i j,?_⟩
  intro x i _
  rw [test_val p (zero_lt_one.trans i),max_eq_right]
  exact (clip_emb a).symm.trans_le (clip_mono (le_mul_of_one_le_right bot_le i.le))

end Sub.S5487s51
