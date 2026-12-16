import Mathlib
import Audit.A3546
import Audit.A3546s4

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3546s4

theorem solution : Audit.A3546.claim_4 ↔ Audit.A3546s4.claim_1 := by
  constructor
  · intro hA N ℓ hℓ1 hℓN ξ b ξ' b' hξ hb hξ'l hξ'rec hb'def hξ'pos
    have hrowℓ : Audit.A3546.rowInsertXi ℓ ξ b ℓ = b ℓ * ξ ℓ := by
      obtain ⟨m, rfl⟩ : ∃ m, ℓ = m + 1 := ⟨ℓ - 1, by omega⟩
      simp [Audit.A3546.rowInsertXi]
    have hrowStep : ∀ k, ℓ < k → Audit.A3546.rowInsertXi ℓ ξ b k =
        b k * (Audit.A3546.rowInsertXi ℓ ξ b (k - 1) + ξ k) := by
      intro k hk
      obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
      have h1 : ¬ m + 1 < ℓ := by omega
      have h2 : ¬ m + 1 = ℓ := by omega
      simp [Audit.A3546.rowInsertXi, h1, h2]
    have hrowB : ∀ k, ℓ < k → Audit.A3546.rowInsertB ℓ ξ b k =
        b k * ξ k * Audit.A3546.rowInsertXi ℓ ξ b (k - 1) /
          (ξ (k - 1) * Audit.A3546.rowInsertXi ℓ ξ b k) := by
      intro k hk
      unfold Audit.A3546.rowInsertB
      rw [if_neg (by omega : ¬ k ≤ ℓ)]
      ring
    have hEqD : ∀ d, ℓ + d ≤ N →
        ξ' (ℓ + d) = Audit.A3546.rowInsertXi ℓ ξ b (ℓ + d) := by
      intro d
      induction d with
      | zero =>
        intro _
        simpa [hrowℓ] using hξ'l
      | succ d ih =>
        intro hd
        have ih' := ih (by omega)
        have hIdx : ℓ + (d + 1) - 1 = ℓ + d := by omega
        have hrec := hξ'rec (ℓ + (d + 1)) (by omega) hd
        rw [hIdx] at hrec
        rw [ih'] at hrec
        rw [hrowStep (ℓ + (d + 1)) (by omega), hIdx]
        exact hrec
    have hEq : ∀ k, ℓ ≤ k → k ≤ N →
        ξ' k = Audit.A3546.rowInsertXi ℓ ξ b k := by
      intro k hkℓ hkN
      have h := hEqD (k - ℓ) (by omega)
      rwa [Nat.add_sub_cancel' hkℓ] at h
    have hA' := hA ℓ N hℓ1 hℓN ξ b hξ hb
    dsimp only at hA'
    obtain ⟨hζl, hkAll⟩ := hA'
    dsimp only
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hEq ℓ le_rfl hℓN]
      exact hζl
    · intro k hk1 hkN
      obtain ⟨e1, e2, e3⟩ := hkAll k (by omega) hkN
      rw [hEq k (by omega) hkN, hEq (k - 1) (by omega) (by omega)]
      exact e1
    · intro k hk1 hkN
      obtain ⟨e1, e2, e3⟩ := hkAll k (by omega) hkN
      rw [hEq k (by omega) hkN, hEq (k - 1) (by omega) (by omega)]
      exact e2
    · intro k hk1 hkN
      obtain ⟨e1, e2, e3⟩ := hkAll k (by omega) hkN
      have hb'eq : b' k = Audit.A3546.rowInsertB ℓ ξ b k := by
        rw [hb'def k hk1 hkN, hrowB k (by omega),
          hEq (k - 1) (by omega) (by omega), hEq k (by omega) hkN]
      rw [hb'eq, hEq (k - 1) (by omega) (by omega)]
      simp only [one_div]
      exact e3
  · intro hB l N hl1 hlN ξ b hξ hb
    have hrowℓ : Audit.A3546.rowInsertXi l ξ b l = b l * ξ l := by
      obtain ⟨m, rfl⟩ : ∃ m, l = m + 1 := ⟨l - 1, by omega⟩
      simp [Audit.A3546.rowInsertXi]
    have hrowStep : ∀ k, l < k → Audit.A3546.rowInsertXi l ξ b k =
        b k * (Audit.A3546.rowInsertXi l ξ b (k - 1) + ξ k) := by
      intro k hk
      obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
      have h1 : ¬ m + 1 < l := by omega
      have h2 : ¬ m + 1 = l := by omega
      simp [Audit.A3546.rowInsertXi, h1, h2]
    have hrowB : ∀ k, l < k → Audit.A3546.rowInsertB l ξ b k =
        b k * ξ k * Audit.A3546.rowInsertXi l ξ b (k - 1) /
          (ξ (k - 1) * Audit.A3546.rowInsertXi l ξ b k) := by
      intro k hk
      unfold Audit.A3546.rowInsertB
      rw [if_neg (by omega : ¬ k ≤ l)]
      ring
    have hrowPosD : ∀ d, l + d ≤ N →
        0 < Audit.A3546.rowInsertXi l ξ b (l + d) := by
      intro d
      induction d with
      | zero =>
        intro _
        simpa [hrowℓ] using
          mul_pos (hb l le_rfl hlN) (hξ l le_rfl hlN)
      | succ d ih =>
        intro hd
        have ih' := ih (by omega)
        have hIdx : l + (d + 1) - 1 = l + d := by omega
        rw [hrowStep (l + (d + 1)) (by omega), hIdx]
        exact mul_pos (hb _ (by omega) hd)
          (add_pos ih' (hξ _ (by omega) hd))
    have hrowPos : ∀ k, l ≤ k → k ≤ N →
        0 < Audit.A3546.rowInsertXi l ξ b k := by
      intro k hkl hkN
      have h := hrowPosD (k - l) (by omega)
      rwa [Nat.add_sub_cancel' hkl] at h
    have hB' := hB N l hl1 hlN ξ b (Audit.A3546.rowInsertXi l ξ b)
      (Audit.A3546.rowInsertB l ξ b) hξ hb hrowℓ
      (fun k hk _ => hrowStep k (by omega))
      (fun k hk _ => hrowB k (by omega)) hrowPos
    dsimp only at hB'
    obtain ⟨hζl, hη, hζ2, hb'c⟩ := hB'
    dsimp only
    refine ⟨hζl, ?_⟩
    intro k hk hkN
    have hk1 : l + 1 ≤ k := by omega
    refine ⟨hη k hk1 hkN, hζ2 k hk1 hkN, ?_⟩
    simpa [one_div] using hb'c k hk1 hkN

end Sub.S3546s4
