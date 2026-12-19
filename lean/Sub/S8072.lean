import Mathlib
import Audit.A7215

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8072

open Audit.A7215

abbrev g : RAAG (⊥ : SimpleGraph Unit) := generator ()

theorem generator_ne_one : g ≠ 1 := by
  intro h
  have hmem : FreeGroup.of () ∈ Subgroup.normalClosure (commRelators (⊥ : SimpleGraph Unit)) := by
    rw [← PresentedGroup.mk_eq_one_iff]
    exact h
  have hempty : commRelators (⊥ : SimpleGraph Unit) = ∅ := by
    ext r
    simp [commRelators]
  rw [hempty, Subgroup.normalClosure_empty, Subgroup.mem_bot] at hmem
  exact FreeGroup.of_ne_one () hmem

theorem no_join (H : Subgroup (RAAG (⊥ : SimpleGraph Unit))) : ¬ IsJoinSubgroup (⊥ : SimpleGraph Unit) H := by
  rintro ⟨J, hcomplete, ⟨J1, J2, h1, h2, hdisj, hunion, hadj⟩, hH⟩
  obtain ⟨v, hv⟩ := h1
  obtain ⟨w, hw⟩ := h2
  exact absurd (hadj v hv w hw) (by simp)

theorem not_joinLengthAtMost (k : Nat) : ¬ JoinLengthAtMost (⊥ : SimpleGraph Unit) g k := by
  rintro ⟨l, hlen, hall, hprod⟩
  have hnil : l = [] := by
    cases l with
    | nil => rfl
    | cons a t =>
        obtain ⟨H, hH, ha⟩ := hall a (by simp)
        exact absurd hH (no_join H)
  rw [hnil] at hprod
  simp at hprod
  exact generator_ne_one hprod.symm

theorem joinLength_eq_top : joinLength (⊥ : SimpleGraph Unit) g = ⊤ := by
  have hS : {x : ℕ∞ | ∃ k : Nat, x = (k : ℕ∞) ∧ JoinLengthAtMost (⊥ : SimpleGraph Unit) g k} = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    rintro x ⟨k, rfl, hk⟩
    exact not_joinLengthAtMost k hk
  simp [joinLength, hS]

theorem minimalWordLength_le_one : minimalWordLength (Γ := ⊥) g ≤ 1 := by
  apply Nat.sInf_le
  refine ⟨FreeGroup.of (), ?_, ?_⟩
  · simp [FreeGroup.toWord_of]
  · rfl

theorem separationLength_le_one : separationLength (⊥ : SimpleGraph Unit) g ≤ 1 := by
  letI : DecidableEq Unit := Classical.decEq Unit
  apply sSup_le
  rintro x ⟨k, rfl, w, hw, S, hcard, hsep⟩
  have h1 : k ≤ w.toWord.length := by
    rw [← hcard]
    simpa only [Fintype.card_fin] using Finset.card_le_univ S
  have h2 : w.toWord.length = minimalWordLength (Γ := ⊥) g := hw.2
  have h4 : minimalWordLength (Γ := ⊥) g ≤ 1 := minimalWordLength_le_one
  have h3 : k ≤ 1 := by omega
  exact_mod_cast h3

theorem refute_claim_2 : ¬ claim_2 := by
  intro h
  have hb := h Unit (⊥ : SimpleGraph Unit) g
  have h3 : joinLength (⊥ : SimpleGraph Unit) g ≤ 3 := by
    calc joinLength (⊥ : SimpleGraph Unit) g
        ≤ 2 * separationLength (⊥ : SimpleGraph Unit) g + 1 := hb.2
      _ ≤ 2 * 1 + 1 := by
          have hmul : 2 * separationLength (⊥ : SimpleGraph Unit) g ≤ 2 * 1 := mul_le_mul_right separationLength_le_one 2
          convert add_le_add_right hmul 1 using 1 <;> ring
      _ = 3 := by norm_num
  have h4 : (4 : ℕ∞) ≤ joinLength (⊥ : SimpleGraph Unit) g := by
    rw [joinLength_eq_top]
    exact le_top
  have h43 : (4 : ℕ∞) ≤ 3 := le_trans h4 h3
  norm_num at h43

end Sub.S8072
