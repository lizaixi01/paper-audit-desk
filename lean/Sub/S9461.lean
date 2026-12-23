import Mathlib
import Audit.A9074

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9461

open Audit.A9074

theorem auxPeriodPos (μ : ℕ) (x : ZMod (3 ^ 1)) : 1 ≤ sequencePeriod μ x := by
  have hex : ∃ L : ℕ, UltimatelyPeriodic μ x L := by
    obtain ⟨i, j, hij, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt
      (fun t : Fin 4 => sequenceOrbit μ x t.val) (by simp)
    wlog hlt : i.val < j.val generalizing i j with H
    · exact H j i (fun h => hij h.symm) heq.symm
        (lt_of_le_of_ne (Nat.le_of_not_lt hlt)
          (fun h => hij (Fin.ext h.symm)))
    refine ⟨j.val - i.val, Nat.sub_pos_of_lt hlt, i.val, fun k => ?_⟩
    have e1 : k + i.val + (j.val - i.val) = k + j.val := by omega
    rw [e1]
    simp only [sequenceOrbit] at heq ⊢
    rw [Function.iterate_add_apply, Function.iterate_add_apply, heq]
  classical
  unfold sequencePeriod
  rw [dif_pos hex]
  exact (Nat.find_spec hex).1

theorem refute_claim_2 : ¬ claim_2 := by
  intro h
  have h1 := h 1 1 le_rfl
  have hge : 1 ≤ maximumPeriod 1 1 := by
    unfold maximumPeriod
    exact le_trans (auxPeriodPos 1 0)
      (Finset.le_sup (Finset.mem_univ (0 : ZMod (3 ^ 1))))
  have hgeQ : (1 : ℚ) ≤ (maximumPeriod 1 1 : ℚ) := by exact_mod_cast hge
  norm_num at h1
  linarith

end Sub.S9461
