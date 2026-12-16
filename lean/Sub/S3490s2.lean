import Mathlib
import Audit.A3490
import Audit.A3490s2

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3490s2

theorem solution : Audit.A3490.claim_2 ↔ Audit.A3490s2.claim_1 := by
  have keyCap : ∀ (N : ℕ) (A : Finset (Fin N → ZMod 3)),
      Audit.A3490.IsCapSet A ↔ Audit.A3490s2.IsCapSet N A := by
    intro N A
    have hthree : ∀ v : Fin N → ZMod 3, v + v + v = 0 := by
      intro v
      funext i
      simp only [Pi.add_apply, Pi.zero_apply]
      have hx : ∀ x : ZMod 3, x + x + x = 0 := by decide
      exact hx (v i)
    constructor
    · intro h a ha b hb c hc hsum
      unfold Audit.A3490.IsCapSet at h
      by_cases hab : a = b
      · have hsum' : a + a + c = 0 := by
          rw [← hab] at hsum
          exact hsum
        have heq : a + a + c = a + a + a := by rw [hsum', hthree a]
        have hca : c = a := add_left_cancel heq
        exact ⟨hab, by rw [← hab, hca]⟩
      · by_cases hbc : b = c
        · have hsum' : a + b + b = 0 := by
            rw [← hbc] at hsum
            exact hsum
          have heq : b + b + a = b + b + b := by
            have e1 : b + b + a = a + b + b := by abel
            rw [e1, hsum', hthree b]
          have hab' : a = b := add_left_cancel heq
          exact ⟨hab', hbc⟩
        · by_cases hac : a = c
          · have hsum' : a + b + a = 0 := by
              rw [← hac] at hsum
              exact hsum
            have heq : a + a + b = a + a + a := by
              have e1 : a + a + b = a + b + a := by abel
              rw [e1, hsum', hthree a]
            have hba : b = a := add_left_cancel heq
            exact ⟨hba.symm, by rw [hba, hac]⟩
          · exfalso
            exact h a ha b hb c hc hab hbc hac hsum
    · intro h a ha b hb c hc hab hbc hac hsum
      unfold Audit.A3490s2.IsCapSet at h
      have heq := h a ha b hb c hc hsum
      exact hab heq.1
  have keyNo : ∀ (N : ℕ) (A : Finset (Fin N → ZMod 3)),
      Audit.A3490.NoStrongIncrements A ↔ Audit.A3490s2.HasNoStrongIncrements N A := by
    intro N A
    have htop : Module.finrank (ZMod 3) (Fin N → ZMod 3) = N := by simp
    have hfin : ∀ V : Submodule (ZMod 3) (Fin N → ZMod 3),
        Module.finrank (ZMod 3) V ≤ N := by
      intro V
      have hle : Module.finrank (ZMod 3) V ≤ Module.finrank (ZMod 3) (Fin N → ZMod 3) :=
        Submodule.finrank_le V
      rw [htop] at hle
      exact hle
    constructor
    · intro h
      unfold Audit.A3490.NoStrongIncrements at h
      dsimp only at h
      unfold Audit.A3490s2.HasNoStrongIncrements
      intro V hcond
      have hd : 2 * (N - Module.finrank (ZMod 3) V) ≤ N := by
        have hc2 : (((2 * (N - Module.finrank (ZMod 3) V) : ℕ) : ℝ)) ≤ (N : ℝ) := by
          push_cast
          linarith
        exact_mod_cast hc2
      have hV := h V hd
      rw [Nat.sub_sub_self (hfin V)] at hV
      unfold Audit.A3490s2.density
      exact hV
    · intro h
      unfold Audit.A3490s2.HasNoStrongIncrements at h
      unfold Audit.A3490.NoStrongIncrements
      dsimp only
      intro V hd
      have hcond : ((N - Module.finrank (ZMod 3) V : ℕ) : ℝ) ≤ (N : ℝ) / 2 := by
        have hc2 : (((2 * (N - Module.finrank (ZMod 3) V) : ℕ) : ℝ)) ≤ ((N : ℕ) : ℝ) := by
          exact_mod_cast hd
        push_cast at hc2
        linarith
      have hV := h V hcond
      unfold Audit.A3490s2.density at hV
      rw [Nat.sub_sub_self (hfin V)]
      exact hV
  constructor
  · intro h
    obtain ⟨ε, C, hε, hmain⟩ := h
    refine ⟨ε, hε, C, ?_⟩
    intro N hN A hcap hno
    exact hmain N hN A ((keyCap N A).mpr hcap) ((keyNo N A).mpr hno)
  · intro h
    obtain ⟨ε, hε, C, hmain⟩ := h
    refine ⟨ε, C, hε, ?_⟩
    intro N hN A hcap hno
    exact hmain N hN A ((keyCap N A).mp hcap) ((keyNo N A).mp hno)

end Sub.S3490s2
