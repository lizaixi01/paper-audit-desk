import Mathlib
import Audit.A10219
import Audit.A10219s60

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10219s60

open Audit.A10219 Audit.A10219s60 Matrix

private theorem dimBound {n r : ℕ} (U : RMat n r) (h : frame U) : r ≤ n := by
  have hr := (Matrix.rank_mul_le_left Uᵀ U).trans (Matrix.rank_le_width Uᵀ)
  unfold frame at h
  rwa [h, Matrix.rank_one, Fintype.card_fin] at hr

private theorem normOrder {m n : ℕ} (X Y : RMat m n) :
    frobNorm X ≤ frobNorm Y ↔ energy X ≤ energy Y := by
  unfold frobNorm energy pairing
  rw [Real.sqrt_le_sqrt_iff (by positivity)]
  simp only [sq]

private theorem masked {m n : ℕ} (S : Edges m n) (Y : RMat m n) :
    supported S Y ↔ Y = pOmega S Y := by
  constructor
  · intro hs
    ext i j
    by_cases hm : (i,j) ∈ S
    · simp [pOmega,hm]
    · simp [pOmega,hm,hs i j hm]
  · intro he i j hm
    simpa only [pOmega, Matrix.of_apply, if_neg hm] using congrArg (fun M => M i j) he

theorem solution : Audit.A10219.claim_60 ↔ Audit.A10219s60.claim_1 := by
  constructor
  · intro h m n r u v S Y _ _ _ _ hu hv hY
    obtain ⟨h1,h2⟩ := h m n r S (colMatrix u) (colMatrix v) hu hv Y hY.1
      (fun Z hz => (normOrder Y Z).mp (hY.2 Z hz))
    exact ⟨(masked S Y).mp h1, h2⟩
  · intro h m n r S U V hu hv Y hy hmin
    by_cases hm : m = 0
    · subst m
      exact ⟨fun i => Fin.elim0 i, Subsingleton.elim _ _⟩
    by_cases hn : n = 0
    · subst n
      exact ⟨fun _ j => Fin.elim0 j, Subsingleton.elim _ _⟩
    obtain ⟨h1,h2⟩ := h m n r (fun k i => U i k) (fun k j => V j k) S Y
      (Nat.pos_of_ne_zero hm) (Nat.pos_of_ne_zero hn) (dimBound _ hu) (dimBound _ hv) hu hv
      ⟨hy, fun Z hz => (normOrder Y Z).mpr (hmin Z hz)⟩
    exact ⟨(masked S Y).mpr h1,h2⟩

end Sub.S10219s60
