import Mathlib
import Audit.A2540
import Audit.A2540s1

set_option autoImplicit false

namespace Sub.S2540s1

theorem solution : Audit.A2540.claim_1 ↔ Audit.A2540s1.claim_1 := by
  constructor
  · intro h1 k
    by_cases hk0 : k = 0
    · subst hk0
      apply Set.infinite_of_injective_forall_mem (f := fun n : ℕ => (0, n + 1))
      · intro m n h
        have h2 : m + 1 = n + 1 := congrArg Prod.snd h
        omega
      · intro n
        refine ⟨by simp, fun i hi => ?_⟩
        exact (Nat.not_lt_zero i hi).elim
    · have hkpos : 0 < k := Nat.pos_of_ne_zero hk0
      have hprog := h1 k hkpos
      haveI : Infinite ↥(Audit.A2540.gtProgressions {p | Nat.Prime p} k) :=
        Set.infinite_coe_iff.mpr hprog
      have hchoose : ∀ S : ↥(Audit.A2540.gtProgressions {p | Nat.Prime p} k),
          ∃ p : ℕ × ℕ, p ∈ {p : ℕ × ℕ | p.2 ≠ 0 ∧ ∀ i : ℕ, i < k →
            Nat.Prime (p.1 + i * p.2)} ∧
            Set.range (fun i : Fin k => p.1 + i.val * p.2) = S.val := by
        intro S
        obtain ⟨a, d, hdpos, hSeq, hsub⟩ := S.property
        refine ⟨(a, d), ⟨hdpos.ne', fun i hi => ?_⟩, hSeq.symm⟩
        have hmemS : a + i * d ∈ S.val := by
          rw [hSeq]
          exact ⟨⟨i, hi⟩, rfl⟩
        exact hsub hmemS
      choose g hgmem hgEq using hchoose
      apply Set.infinite_of_injective_forall_mem (f := g)
      · intro S T hST
        apply Subtype.ext
        rw [← hgEq S, ← hgEq T, hST]
      · intro S
        exact hgmem S
  · intro h2 k hkpos
    by_cases hk1 : k = 1
    · subst hk1
      have hInfPrimes : {p : ℕ | Nat.Prime p}.Infinite := by
        intro hfin
        obtain ⟨B, hB⟩ := hfin.bddAbove
        obtain ⟨p, hpge, hpprime⟩ := Nat.exists_infinite_primes (B + 1)
        have hple : p ≤ B := hB (show p ∈ {p : ℕ | Nat.Prime p} from hpprime)
        omega
      haveI : Infinite ↥{p : ℕ | Nat.Prime p} :=
        Set.infinite_coe_iff.mpr hInfPrimes
      apply Set.infinite_of_injective_forall_mem
        (f := fun p : ↥{p : ℕ | Nat.Prime p} => ({p.val} : Set ℕ))
      · intro p q h
        apply Subtype.ext
        exact Set.singleton_eq_singleton_iff.mp h
      · intro p
        refine ⟨p.val, 1, by norm_num, ?_, ?_⟩
        · ext x
          constructor
          · intro hx
            rw [Set.mem_singleton_iff] at hx
            subst hx
            exact ⟨⟨0, by norm_num⟩, by simp⟩
          · rintro ⟨i, rfl⟩
            have hi : i.val = 0 := by
              have hlt := i.isLt
              omega
            simp [hi]
        · intro x hx
          rw [Set.mem_singleton_iff] at hx
          subst hx
          exact p.property
    · have hk2 : 2 ≤ k := by omega
      have hpair := h2 k
      haveI : Infinite ↥{p : ℕ × ℕ | p.2 ≠ 0 ∧ ∀ i : ℕ, i < k →
          Nat.Prime (p.1 + i * p.2)} :=
        Set.infinite_coe_iff.mpr hpair
      apply Set.infinite_of_injective_forall_mem
        (f := fun p : ↥{p : ℕ × ℕ | p.2 ≠ 0 ∧ ∀ i : ℕ, i < k →
          Nat.Prime (p.1 + i * p.2)} =>
          Set.range (fun i : Fin k => p.val.1 + i.val * p.val.2))
      · intro p q h
        obtain ⟨⟨a, d⟩, hp⟩ := p
        obtain ⟨⟨b, e⟩, hq⟩ := q
        have hEq : Set.range (fun i : Fin k => a + i.val * d) =
            Set.range (fun i : Fin k => b + i.val * e) := h
        have hdne : d ≠ 0 := hp.1
        have hene : e ≠ 0 := hq.1
        have ha_mem : a ∈ Set.range (fun i : Fin k => b + i.val * e) := by
          have ha0 : a ∈ Set.range (fun i : Fin k => a + i.val * d) :=
            ⟨⟨0, by omega⟩, by simp⟩
          rwa [hEq] at ha0
        obtain ⟨j, hj⟩ := ha_mem
        have hb_mem : b ∈ Set.range (fun i : Fin k => a + i.val * d) := by
          have hb0 : b ∈ Set.range (fun i : Fin k => b + i.val * e) :=
            ⟨⟨0, by omega⟩, by simp⟩
          rwa [← hEq] at hb0
        obtain ⟨i, hi⟩ := hb_mem
        have hab : a = b := by
          have hba : b ≤ a := by
            rw [← hj]
            exact Nat.le_add_right _ _
          have hab_le : a ≤ b := by
            rw [← hi]
            exact Nat.le_add_right _ _
          exact le_antisymm hab_le hba
        have had_mem : a + d ∈ Set.range (fun i : Fin k => b + i.val * e) := by
          have had0 : a + d ∈ Set.range (fun i : Fin k => a + i.val * d) :=
            ⟨⟨1, by omega⟩, by simp⟩
          rwa [hEq] at had0
        obtain ⟨j1, hj1⟩ := had_mem
        have hbe_mem : b + e ∈ Set.range (fun i : Fin k => a + i.val * d) := by
          have hbe0 : b + e ∈ Set.range (fun i : Fin k => b + i.val * e) :=
            ⟨⟨1, by omega⟩, by simp⟩
          rwa [← hEq] at hbe0
        obtain ⟨i1, hi1⟩ := hbe_mem
        have hd_eq : d = j1.val * e := by
          rw [hab] at hj1
          exact (Nat.add_left_cancel hj1).symm
        have he_eq : e = i1.val * d := by
          rw [← hab] at hi1
          exact (Nat.add_left_cancel hi1).symm
        have hj1pos : 0 < j1.val := by
          by_contra hzero
          have hz : j1.val = 0 := Nat.eq_zero_of_not_pos hzero
          rw [hz] at hd_eq
          simp at hd_eq
          exact hdne hd_eq
        have hi1pos : 0 < i1.val := by
          by_contra hzero
          have hz : i1.val = 0 := Nat.eq_zero_of_not_pos hzero
          rw [hz] at he_eq
          simp at he_eq
          exact hene he_eq
        have hde : d = e := by
          apply le_antisymm
          · calc
              d = 1 * d := by simp
              _ ≤ i1.val * d := Nat.mul_le_mul hi1pos (le_refl d)
              _ = e := he_eq.symm
          · calc
              e = 1 * e := by simp
              _ ≤ j1.val * e := Nat.mul_le_mul hj1pos (le_refl e)
              _ = d := hd_eq.symm
        apply Subtype.ext
        exact Prod.ext hab hde
      · intro p
        refine ⟨p.val.1, p.val.2, Nat.pos_of_ne_zero p.property.1, rfl, ?_⟩
        intro x hx
        obtain ⟨i, rfl⟩ := hx
        exact p.property.2 i.val i.isLt

end Sub.S2540s1
