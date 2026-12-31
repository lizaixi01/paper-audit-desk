import Mathlib
import Audit.A10236
import Audit.A10236s60

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10236s60

theorem solution : Audit.A10236.claim_60 ↔ Audit.A10236s60.claim_1 := by
  constructor
  · intro h
    let H := h
    unfold Audit.A10236.claim_60 at h
    rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
    unfold Audit.A10236.improves at h1 h2 h3 h4 h5
    rcases h1 with ⟨h1a, h1b⟩
    rcases h2 with ⟨h2a, h2b⟩
    rcases h3 with ⟨h3a, h3b⟩
    rcases h4 with ⟨h4a, h4b⟩
    rcases h5 with ⟨h5a, h5b⟩
    change (26 : ℕ) < 30 at h1a
    change (329 : ℕ) < 374 at h1b
    change (62 : ℕ) < 74 at h2a
    change (246 : ℕ) < 288 at h2b
    change (22 : ℕ) < 42 at h3a
    change (223 : ℕ) < 331 at h3b
    change (27 : ℕ) < 36 at h4a
    change (366 : ℕ) < 458 at h4b
    change (54 : ℕ) < 72 at h5a
    change (315 : ℕ) < 367 at h5b
    unfold Audit.A10236s60.claim_1
    unfold Audit.A10236s60.isisScadSim1P1000
    unfold Audit.A10236s60.isisScadSim1P20000
    unfold Audit.A10236s60.isisScadSim2P1000S5
    unfold Audit.A10236s60.isisScadSim2P1000S8
    unfold Audit.A10236s60.isisScadSim2P20000
    unfold Audit.A10236s60.sisScadSim1P1000
    unfold Audit.A10236s60.sisScadSim1P20000
    unfold Audit.A10236s60.sisScadSim2P1000S5
    unfold Audit.A10236s60.sisScadSim2P1000S8
    unfold Audit.A10236s60.sisScadSim2P20000
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact (fun _ : Audit.A10236.claim_60 => rfl) H
    · exact (fun _ : Audit.A10236.claim_60 => rfl) H
    · exact (fun _ : Audit.A10236.claim_60 => rfl) H
    · exact (fun _ : Audit.A10236.claim_60 => rfl) H
    · exact (fun _ : Audit.A10236.claim_60 => rfl) H
    · exact (fun _ : Audit.A10236.claim_60 => rfl) H
    · exact (fun _ : Audit.A10236.claim_60 => rfl) H
    · exact (fun _ : Audit.A10236.claim_60 => rfl) H
    · exact (fun _ : Audit.A10236.claim_60 => rfl) H
    · exact (fun _ : Audit.A10236.claim_60 => rfl) H
    · have q : (26 : ℚ) < 30 := by exact_mod_cast h1a
      linarith
    · have q : (329 : ℚ) < 374 := by exact_mod_cast h1b
      linarith
    · have q : (22 : ℚ) < 42 := by exact_mod_cast h3a
      linarith
    · have q : (223 : ℚ) < 331 := by exact_mod_cast h3b
      linarith
    · have q : (27 : ℚ) < 36 := by exact_mod_cast h4a
      linarith
    · have q : (366 : ℚ) < 458 := by exact_mod_cast h4b
      linarith
    · have q : (62 : ℚ) < 74 := by exact_mod_cast h2a
      linarith
    · have q : (246 : ℚ) < 288 := by exact_mod_cast h2b
      linarith
    · have q : (54 : ℚ) < 72 := by exact_mod_cast h5a
      linarith
    · have q : (315 : ℚ) < 367 := by exact_mod_cast h5b
      linarith
  · intro k
    unfold Audit.A10236s60.claim_1 at k
    rcases k with ⟨k1, k2, k3, k4, k5, k6, k7, k8, k9, k10,
      k11, k12, k13, k14, k15, k16, k17, k18, k19, k20⟩
    change (13 : ℚ) < 15 at k11
    change (329 : ℚ) / 1000 < (374 : ℚ) / 1000 at k12
    change (11 : ℚ) < 21 at k13
    change (223 : ℚ) / 1000 < (331 : ℚ) / 1000 at k14
    change (27 : ℚ) / 2 < 18 at k15
    change (366 : ℚ) / 1000 < (458 : ℚ) / 1000 at k16
    change (31 : ℚ) < 37 at k17
    change (246 : ℚ) / 1000 < (288 : ℚ) / 1000 at k18
    change (27 : ℚ) < 36 at k19
    change (315 : ℚ) / 1000 < (367 : ℚ) / 1000 at k20
    unfold Audit.A10236.claim_60
    unfold Audit.A10236.improves
    unfold Audit.A10236.simIa
    unfold Audit.A10236.simIb
    unfold Audit.A10236.simIIa
    unfold Audit.A10236.simIIb
    unfold Audit.A10236.simIIc
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩,
      ?_, ?_, ?_⟩
    · have hr : (26 : ℚ) < 30 := by linarith [k11]
      exact_mod_cast hr
    · have hr : (329 : ℚ) < 374 := by linarith [k12]
      exact_mod_cast hr
    · have hr : (62 : ℚ) < 74 := by linarith [k17]
      exact_mod_cast hr
    · have hr : (246 : ℚ) < 288 := by linarith [k18]
      exact_mod_cast hr
    · have hr : (22 : ℚ) < 42 := by linarith [k13]
      exact_mod_cast hr
    · have hr : (223 : ℚ) < 331 := by linarith [k14]
      exact_mod_cast hr
    · have hr : (27 : ℚ) < 36 := by linarith [k15]
      exact_mod_cast hr
    · have hr : (366 : ℚ) < 458 := by linarith [k16]
      exact_mod_cast hr
    · have hr : (54 : ℚ) < 72 := by linarith [k19]
      exact_mod_cast hr
    · have hr : (315 : ℚ) < 367 := by linarith [k20]
      exact_mod_cast hr
    · have hd : (374 : ℚ) / 1000 - Audit.A10236s60.isisScadSim1P1000.estimationError
            < (331 : ℚ) / 1000 - Audit.A10236s60.isisScadSim2P1000S5.estimationError := by
        rw [k2, k4]
        norm_num
      have hr : (45 : ℚ) < 108 := by linarith [hd]
      change (45 : ℕ) < 108
      exact_mod_cast hr
    · have hd : (374 : ℚ) / 1000 - Audit.A10236s60.isisScadSim1P1000.estimationError
            < (458 : ℚ) / 1000 - Audit.A10236s60.isisScadSim2P1000S8.estimationError := by
        rw [k2, k6]
        norm_num
      have hr : (45 : ℚ) < 92 := by linarith [hd]
      change (45 : ℕ) < 92
      exact_mod_cast hr
    · have hd : (288 : ℚ) / 1000 - Audit.A10236s60.isisScadSim1P20000.estimationError
            < (367 : ℚ) / 1000 - Audit.A10236s60.isisScadSim2P20000.estimationError := by
        rw [k8, k10]
        norm_num
      have hr : (42 : ℚ) < 52 := by linarith [hd]
      change (42 : ℕ) < 52
      exact_mod_cast hr

end Sub.S10236s60
