import Mathlib
import Audit.A2443
import Audit.A2443s2

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2443s2

theorem solution : Audit.A2443.claim_2 ↔ Audit.A2443s2.claim_1 := by
  have heq : ∀ i, Audit.A2443.omega7 i = Audit.A2443s2.omega i := fun i => rfl
  have hdz : ∀ b : ZMod 7, Audit.A2443s2.delta 0 b = if b = 0 then 7 else 0 := by
    intro b
    by_cases hb : b = 0
    · rw [if_pos hb]
      subst hb
      unfold Audit.A2443s2.delta Audit.A2443s2.f1
      simp
    · rw [if_neg hb]
      unfold Audit.A2443s2.delta Audit.A2443s2.f1
      simp only [add_zero, sub_self]
      have hempty : (Finset.univ.filter fun x : ZMod 7 => (0 : ZMod 7) = b) = ∅ := by
        apply Finset.filter_false_of_mem
        intro x _
        intro hxb
        apply hb
        exact hxb.symm
      rw [hempty]
      simp
  have hrel : (Audit.A2443s2.omega 0 = 18 ∧ Audit.A2443s2.omega 1 = 12 ∧
        Audit.A2443s2.omega 2 = 18 ∧ Audit.A2443s2.omega 7 = 1) →
      (Audit.A2443s2.Delta = 2 ∧ ∀ i, i ≠ 0 → i ≠ 1 → i ≠ 2 → i ≠ 7 →
        Audit.A2443s2.omega i = 0) := by
    intro h
    obtain ⟨h0, h1, h2, h7⟩ := h
    have hdle : ∀ a b : ZMod 7, Audit.A2443s2.delta a b ≤ 7 := by
      intro a b
      unfold Audit.A2443s2.delta
      exact le_trans (Finset.card_filter_le _ _) (by simp)
    have hsum : Finset.sum (Finset.range 8) Audit.A2443s2.omega = 49 := by
      have hcard := Finset.card_eq_sum_card_fiberwise
        (s := (Finset.univ : Finset (ZMod 7 × ZMod 7)))
        (t := Finset.range 8)
        (f := fun p : ZMod 7 × ZMod 7 => Audit.A2443s2.delta p.1 p.2)
        (by
          intro p _
          simp only [Finset.mem_coe, Finset.mem_range]
          exact Nat.lt_succ_of_le (hdle p.1 p.2))
      have h49 : (Finset.univ : Finset (ZMod 7 × ZMod 7)).card = 49 := by simp
      rw [h49] at hcard
      exact hcard.symm
    simp [Finset.sum_range_succ, h0, h1, h2, h7] at hsum
    have hvan : ∀ i, i ≠ 0 → i ≠ 1 → i ≠ 2 → i ≠ 7 → Audit.A2443s2.omega i = 0 := by
      intro i hi0 hi1 hi2 hi7
      by_cases hi8 : i ≤ 7
      · interval_cases i <;> omega
      · unfold Audit.A2443s2.omega
        apply Finset.card_eq_zero.mpr
        rw [Finset.filter_eq_empty_iff]
        intro p _ hp
        have hple := hdle p.1 p.2
        omega
    have hupper : ∀ a ∈ Finset.univ.erase (0 : ZMod 7), ∀ b : ZMod 7,
        Audit.A2443s2.delta a b ≤ 2 := by
      intro a ha b
      have ha0 : a ≠ 0 := (Finset.mem_erase.mp ha).1
      by_contra hgt
      push_neg at hgt
      by_cases hd7 : Audit.A2443s2.delta a b = 7
      · have h00 : Audit.A2443s2.delta 0 0 = 7 := by
          have htmp := hdz 0
          simpa using htmp
        have hmem0 : ((0 : ZMod 7), (0 : ZMod 7)) ∈
            Finset.univ.filter (fun p : ZMod 7 × ZMod 7 =>
              Audit.A2443s2.delta p.1 p.2 = 7) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, h00⟩
        have hmemab : (a, b) ∈ Finset.univ.filter (fun p : ZMod 7 × ZMod 7 =>
              Audit.A2443s2.delta p.1 p.2 = 7) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd7⟩
        have hne : ((0 : ZMod 7), (0 : ZMod 7)) ≠ (a, b) := by
          intro hcon
          apply ha0
          have hfst := congrArg Prod.fst hcon
          simpa using hfst.symm
        have hsub : ({((0 : ZMod 7), (0 : ZMod 7)), (a, b)} : Finset (ZMod 7 × ZMod 7)) ⊆
            Finset.univ.filter (fun p : ZMod 7 × ZMod 7 =>
              Audit.A2443s2.delta p.1 p.2 = 7) := by
          intro p hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl
          · exact hmem0
          · exact hmemab
        have hcard := Finset.card_le_card hsub
        rw [Finset.card_pair hne] at hcard
        have hodd : (Finset.univ.filter (fun p : ZMod 7 × ZMod 7 =>
              Audit.A2443s2.delta p.1 p.2 = 7)).card = 1 := h7
        omega
      · have hpos : 0 < Audit.A2443s2.omega (Audit.A2443s2.delta a b) := by
          unfold Audit.A2443s2.omega
          apply Finset.card_pos.mpr
          exact ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
        have hzero := hvan (Audit.A2443s2.delta a b) (by omega) (by omega) (by omega) hd7
        omega
    have hDelta2 : Audit.A2443s2.Delta = 2 := by
      apply le_antisymm
      · unfold Audit.A2443s2.Delta
        apply Finset.sup_le
        intro a ha
        apply Finset.sup_le
        intro b _
        exact hupper a ha b
      · have hpos2 : 0 < Audit.A2443s2.omega 2 := by omega
        unfold Audit.A2443s2.omega at hpos2
        obtain ⟨p, hp⟩ := Finset.card_pos.mp hpos2
        have hpdelta : Audit.A2443s2.delta p.1 p.2 = 2 :=
          (Finset.mem_filter.mp hp).2
        have hp1 : p.1 ≠ 0 := by
          intro hzero1
          have htmp := hdz p.2
          rw [hzero1] at hpdelta
          rw [htmp] at hpdelta
          by_cases hb : p.2 = 0
          · rw [if_pos hb] at hpdelta
            omega
          · rw [if_neg hb] at hpdelta
            omega
        have hinner := Finset.le_sup (s := (Finset.univ : Finset (ZMod 7)))
          (f := fun b : ZMod 7 => Audit.A2443s2.delta p.1 b) (Finset.mem_univ p.2)
        have houter := Finset.le_sup (s := Finset.univ.erase (0 : ZMod 7))
          (f := fun a : ZMod 7 => Finset.univ.sup fun b : ZMod 7 =>
            Audit.A2443s2.delta a b)
          (Finset.mem_erase.mpr ⟨hp1, Finset.mem_univ p.1⟩)
        have hle : Audit.A2443s2.delta p.1 p.2 ≤ Audit.A2443s2.Delta := by
          unfold Audit.A2443s2.Delta
          exact le_trans hinner houter
        omega
    exact ⟨hDelta2, hvan⟩
  constructor
  · intro h
    unfold Audit.A2443.claim_2 at h
    obtain ⟨h0, h1, h2, h7⟩ := h
    rw [heq 0] at h0
    rw [heq 1] at h1
    rw [heq 2] at h2
    rw [heq 7] at h7
    obtain ⟨hDelta2, hvan⟩ := hrel ⟨h0, h1, h2, h7⟩
    unfold Audit.A2443s2.claim_1
    exact ⟨hDelta2, h0, h1, h2, h7, hvan⟩
  · intro h
    unfold Audit.A2443s2.claim_1 at h
    obtain ⟨_, h0, h1, h2, h7, _⟩ := h
    unfold Audit.A2443.claim_2
    rw [heq 0, heq 1, heq 2, heq 7]
    exact ⟨h0, h1, h2, h7⟩

end Sub.S2443s2
