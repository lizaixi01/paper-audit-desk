import Audit.A4067
import Audit.A4067s7

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S4067s7

open Finset

theorem permBridge (m : ℕ) (π : ℕ → ℕ) :
    Audit.A4067.IsPermOn m π ↔ Audit.A4067s7.permutationOn m π := by
  unfold Audit.A4067.IsPermOn Audit.A4067s7.permutationOn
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
    Audit.A4067.IsZCP L Z A B ↔ Audit.A4067s7.zcp L Z A B := by
  unfold Audit.A4067.IsZCP Audit.A4067s7.zcp
  constructor
  · rintro ⟨hL,h0,hz⟩
    exact ⟨hz,hL,h0⟩
  · rintro ⟨hz,hL,h0⟩
    exact ⟨hL,h0,hz⟩

theorem zcapBridge (L M Z W : ℕ) (A B : ℕ → ℕ → ℂ) :
    Audit.A4067.IsZCAP L M Z W A B ↔ Audit.A4067s7.zcap L M Z W A B := by
  unfold Audit.A4067.IsZCAP Audit.A4067s7.zcap
  exact and_comm

set_option maxHeartbeats 100000 in
theorem solution : Audit.A4067.claim_7 ↔ Audit.A4067s7.claim_1 := by
  unfold Audit.A4067.claim_7 Audit.A4067s7.claim_1
  constructor
  · intro h q n m t v hq he hn hv ht dα π₁ π₂ p vv hπ₁ hπ₂ hGDJ hBin
    have H := h q n m t v hq he hn hv ht dα π₁ π₂
      ((permBridge m π₁).mpr hπ₁) ((permBridge n π₂).mpr hπ₂) p vv
      (Audit.A4067s7.firstBinary m t π₁ p) (Audit.A4067s7.secondBinary m t π₁ p)
      (Audit.A4067s7.firstGDJ q n π₂ vv) (Audit.A4067s7.secondGDJ q n π₂ vv)
      ((zcpBridge _ _ _ _).mpr hGDJ) ((zcpBridge _ _ _ _).mpr hBin)
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    exact (zcapBridge _ _ _ _ _ _).mp H
  · intro h q n m t v hq he hn hv ht dα π₁ π₂ hπ₁ hπ₂ p vv a b c d hGDJ hBin ha hb hc hd
    have ea : a = Audit.A4067s7.firstBinary m t π₁ p := funext ha
    subst a
    have eb : b = Audit.A4067s7.secondBinary m t π₁ p := funext hb
    subst b
    have ec : c = Audit.A4067s7.firstGDJ q n π₂ vv := funext hc
    subst c
    have ed : d = Audit.A4067s7.secondGDJ q n π₂ vv := funext hd
    subst d
    exact (zcapBridge _ _ _ _ _ _).mpr
      (h q n m t v hq he hn hv ht dα π₁ π₂ p vv ((permBridge m π₁).mp hπ₁)
          ((permBridge n π₂).mp hπ₂) ((zcpBridge _ _ _ _).mp hGDJ) ((zcpBridge _ _ _ _).mp hBin))

end Sub.S4067s7
