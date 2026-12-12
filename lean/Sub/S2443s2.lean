import Mathlib
import Audit.A2443
import Audit.A2443s2

set_option autoImplicit false

namespace Sub.S2443s2

theorem auxDeltaEq2443 {K : Type} [Field K] [Fintype K] [DecidableEq K] (f : K → K) (a b : K) :
    Audit.A2443s2.deltaCount f a b = Audit.A2443.deltaCount K f a b := by
  unfold Audit.A2443s2.deltaCount Audit.A2443.deltaCount
  rw [Fintype.card_subtype]

theorem auxOmegaEq2443 {K : Type} [Field K] [Fintype K] [DecidableEq K] (f : K → K) (i : ℕ) :
    Audit.A2443s2.omegaCount f i = Audit.A2443.omegaCount K f i := by
  unfold Audit.A2443s2.omegaCount Audit.A2443.omegaCount
  rw [Fintype.card_subtype]
  apply congrArg Finset.card
  apply Finset.filter_congr
  intro p _
  rw [auxDeltaEq2443]

theorem solution : Audit.A2443.claim_2 ↔ Audit.A2443s2.claim_1 := by
  constructor
  · intro h
    exact (Audit.A2443.refute_claim_2 h).elim
  · intro h
    letI : Fact (Nat.Prime 7) := ⟨by norm_num⟩
    have hspec := h 7 1 (ZMod 7) (by norm_num) ⟨3, rfl⟩ ⟨0, rfl⟩ (by norm_num) (by decide) (by simp)
    have h12s := (hspec.2.2.2 (by norm_num)).2.2.1
    have hf : (Audit.A2443s2.fOne (K := ZMod 7) ((7 ^ 1 + 3) / 2)) = Audit.A2443.f7 := by
      funext x
      simp [Audit.A2443s2.fOne, Audit.A2443.f7]
    have hEq := auxOmegaEq2443 (K := ZMod 7) (Audit.A2443s2.fOne (K := ZMod 7) ((7 ^ 1 + 3) / 2)) 1
    have h12f : Audit.A2443.omegaCount (ZMod 7) (Audit.A2443s2.fOne (K := ZMod 7) ((7 ^ 1 + 3) / 2)) 1 = 12 :=
      hEq.symm.trans h12s
    rw [hf] at h12f
    have h18o : Audit.A2443.omega7 1 = 18 := by decide
    have h18 : Audit.A2443.omegaCount (ZMod 7) Audit.A2443.f7 1 = 18 := h18o
    rw [h18] at h12f
    norm_num at h12f

end Sub.S2443s2
