import Audit.A4030
import Audit.A4030s12

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S6097

private lemma ineq_equiv (q p n k N : ℕ) (hq : 2 ≤ q) (hn : n ≤ q - 2) :
    |(q : ℤ) * (N : ℤ) - (n.choose k : ℤ)| ≤
      ((q : ℤ) - (p : ℤ)) *
        (((k + q - n - 2).choose (q - n - 2) : ℕ) : ℤ) *
        (((q / p - 1).choose (k / p) : ℕ) : ℤ) ↔
    |(N : ℝ) - (n.choose k : ℝ) / (q : ℝ)| ≤
      ((q : ℝ) - (p : ℝ)) / (q : ℝ) *
        (((k + (q - n - 2)).choose (q - n - 2) : ℕ) : ℝ) *
        (((q / p - 1).choose (k / p) : ℕ) : ℝ) := by
  have hsub : k + q - n - 2 = k + (q - n - 2) := by omega
  rw [hsub]
  have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hqne : (q : ℝ) ≠ 0 := ne_of_gt hqR
  have hlhs : |(q : ℝ) * (N : ℝ) - (n.choose k : ℝ)| =
      (q : ℝ) * |(N : ℝ) - (n.choose k : ℝ) / (q : ℝ)| := by
    have hmul : (q : ℝ) * ((N : ℝ) - (n.choose k : ℝ) / (q : ℝ)) =
        (q : ℝ) * (N : ℝ) - (n.choose k : ℝ) := by
      field_simp [hqne]
    rw [← hmul, abs_mul, abs_of_pos hqR]
  have hrhs : ((q : ℝ) - (p : ℝ)) *
      (((k + (q - n - 2)).choose (q - n - 2) : ℕ) : ℝ) *
      (((q / p - 1).choose (k / p) : ℕ) : ℝ) =
      (q : ℝ) * (((q : ℝ) - (p : ℝ)) / (q : ℝ) *
        (((k + (q - n - 2)).choose (q - n - 2) : ℕ) : ℝ) *
        (((q / p - 1).choose (k / p) : ℕ) : ℝ)) := by
    field_simp [hqne]
  have hcast :
      (|(q : ℤ) * (N : ℤ) - (n.choose k : ℤ)| ≤
        ((q : ℤ) - (p : ℤ)) *
          (((k + (q - n - 2)).choose (q - n - 2) : ℕ) : ℤ) *
          (((q / p - 1).choose (k / p) : ℕ) : ℤ)) ↔
      (|(q : ℝ) * (N : ℝ) - (n.choose k : ℝ)| ≤
        ((q : ℝ) - (p : ℝ)) *
          (((k + (q - n - 2)).choose (q - n - 2) : ℕ) : ℝ) *
          (((q / p - 1).choose (k / p) : ℕ) : ℝ)) := by
    exact_mod_cast Iff.rfl
  rw [hcast, hlhs, hrhs]
  exact ⟨fun h => le_of_mul_le_mul_left h hqR,
    fun h => mul_le_mul_of_nonneg_left h hqR.le⟩

theorem solution : Audit.A4030.claim_12 ↔ Audit.A4030s12.claim_1 := by
  constructor
  · intro h F instF instFin instDec D k b
    dsimp only
    intro hp hk hkn hnq
    have hq : 2 ≤ Fintype.card F := by
      have := @Fintype.one_lt_card F instFin (inferInstanceAs (Nontrivial F))
      omega
    have h1 := @h F instF instDec instFin (ringChar F) (ringChar.charP F) hp D k b hk hkn hnq
    have h2 := (ineq_equiv (Fintype.card F) (ringChar F) D.card k
      (Audit.A4030.numS k b D) hq hnq).mp h1
    exact h2
  · intro h F instF instDec instFin p instChar hp D k b hk hkn hnq
    have hq : 2 ≤ Fintype.card F := by
      have := @Fintype.one_lt_card F instFin (inferInstanceAs (Nontrivial F))
      omega
    have hp_eq : ringChar F = p := @CharP.eq F _ (ringChar F) p (ringChar.charP F) instChar
    have hp' : ringChar F < Fintype.card F := by rw [hp_eq]; exact hp
    have h1 := @h F instF instFin instDec D k b hp' hk hkn hnq
    have h2 := (ineq_equiv (Fintype.card F) (ringChar F) D.card k
      (Audit.A4030.numS k b D) hq hnq).mpr h1
    rw [hp_eq] at h2
    exact h2

end Sub.S6097
