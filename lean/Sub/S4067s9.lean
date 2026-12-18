import Audit.A4067
import Audit.A4067s9

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S4067s9

open Finset

theorem permBridge (m : ℕ) (π : ℕ → ℕ) :
    Audit.A4067.IsPermOn m π ↔ Audit.A4067s9.permutationOn m π := by
  unfold Audit.A4067.IsPermOn Audit.A4067s9.permutationOn
  constructor
  · rintro ⟨hr,hi⟩
    refine ⟨fun i h => mem_Icc.mpr (hr i (mem_Icc.mp h).1 (mem_Icc.mp h).2),?_⟩
    intro i hi' j hj' he
    exact hi i j (mem_Icc.mp hi').1 (mem_Icc.mp hi').2 (mem_Icc.mp hj').1 (mem_Icc.mp hj').2 he
  · rintro ⟨hr,hi⟩
    refine ⟨fun i h1 h2 => mem_Icc.mp (hr i (mem_Icc.mpr ⟨h1,h2⟩)),?_⟩
    intro i j hi1 hi2 hj1 hj2 he
    exact hi i (mem_Icc.mpr ⟨hi1,hi2⟩) j (mem_Icc.mpr ⟨hj1,hj2⟩) he

theorem zcpBridge (L Z : ℕ) (A B : ℕ → ℂ) :
    Audit.A4067.IsZCP L Z A B ↔ Audit.A4067s9.zcp L Z A B := by
  unfold Audit.A4067.IsZCP Audit.A4067s9.zcp
  constructor
  · rintro ⟨hL,h0,hz⟩
    exact ⟨hz,hL,h0⟩
  · rintro ⟨hz,hL,h0⟩
    exact ⟨hL,h0,hz⟩

theorem zcapBridge (L M Z W : ℕ) (A B : ℕ → ℕ → ℂ) :
    Audit.A4067.IsZCAP L M Z W A B ↔ Audit.A4067s9.zcap L M Z W A B := by
  unfold Audit.A4067.IsZCAP Audit.A4067s9.zcap
  exact and_comm

set_option maxHeartbeats 100000 in
theorem solution : Audit.A4067.claim_9 ↔ Audit.A4067s9.claim_1 := by
  unfold Audit.A4067.claim_9 Audit.A4067s9.claim_1
  constructor
  · intro h q m n hq he hm hn π v hp
    have H := h q m n hq he hm (Nat.zero_le n) hn π ((permBridge m π).mpr hp) v
    exact ⟨(zcapBridge _ _ _ _ _ _).mp H.1,fun eq => (zcpBridge _ _ _ _).mp (H.2 eq)⟩
  · intro h q m n hq he hm _ hn π hp v
    have H := h q m n hq he hm hn π v ((permBridge m π).mp hp)
    exact ⟨(zcapBridge _ _ _ _ _ _).mpr H.1,fun eq => (zcpBridge _ _ _ _).mpr (H.2 eq)⟩

end Sub.S4067s9
