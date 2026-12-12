import Mathlib
import Audit.A2000
import Audit.A2000s1

set_option autoImplicit false

namespace Sub.S2000s1

theorem solution : Audit.A2000.claim_1 ↔ Audit.A2000s1.claim_1 := by
  have hfin2 : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
  have hrep0 : Audit.A2000s1.repVals 0 = 0 := by
    simp [Audit.A2000s1.repVals]
  have h10fin : (1 : Fin 2) ≠ 0 := by decide
  have hrep1 : Audit.A2000s1.repVals 1 = 1 := by
    simp [Audit.A2000s1.repVals, h10fin]
  have hspan0 : ∀ x : ZMod 2, x ∈ Ideal.span {(0 : ZMod 2)} → x = 0 := by
    intro x hx
    simp at hx
    exact hx
  have hm0 : Nat.card ↥(Audit.A2000s1.mSet 0) = 1 := by
    simp [Audit.A2000s1.mSet]
  have hm1 : Nat.card ↥(Audit.A2000s1.mSet 1) = 0 := by
    simp [Audit.A2000s1.mSet, h10fin]
  have hps0 : Audit.A2000s1.principalSize 0 = 1 := by
    unfold Audit.A2000s1.principalSize
    rw [hrep0]
    have e : ↥(Ideal.span {(0 : ZMod 2)}) ≃ Unit := by
      refine ⟨fun _ => (), fun _ => ⟨0, by simp⟩, ?_, ?_⟩
      · intro x
        apply Subtype.ext
        show (0 : ZMod 2) = x.1
        exact (hspan0 x.1 x.2).symm
      · intro x
        exact Subsingleton.elim _ _
    rw [Nat.card_congr e]
    simp
  have hmem1 : ∀ y : ZMod 2, y ∈ Ideal.span {(1 : ZMod 2)} := by
    intro y
    have h1 : (1 : ZMod 2) ∈ Ideal.span {(1 : ZMod 2)} := by simp
    have hy := (Ideal.span {(1 : ZMod 2)}).smul_mem y h1
    simpa using hy
  have hps1 : Audit.A2000s1.principalSize 1 = 2 := by
    unfold Audit.A2000s1.principalSize
    rw [hrep1]
    have e1 : ↥(Ideal.span {(1 : ZMod 2)}) ≃ ZMod 2 := by
      refine ⟨fun x => x.1, fun y => ⟨y, hmem1 y⟩, ?_, ?_⟩
      · intro x
        exact Subtype.ext rfl
      · intro y
        rfl
    rw [Nat.card_congr e1, Nat.card_eq_fintype_card]
    simp
  have hprod : (∏ i : Fin 2, (Audit.A2000s1.principalSize i : ℚ) ^ (2 * Nat.card ↥(Audit.A2000s1.mSet i))) = 1 := by
    rw [Fin.prod_univ_two, hps0, hps1, hm0, hm1]
    norm_num
  have hfun : Nat.card (Fin 1 → ZMod 2) = 2 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_fun]
    simp
  have hcode : Audit.A2000s1.codeCard = 2 := by
    unfold Audit.A2000s1.codeCard
    have e : {c : Fin 1 → ZMod 2 // Audit.A2000s1.codeWhole c} ≃ (Fin 1 → ZMod 2) := by
      refine ⟨fun c => c.1, fun c => ⟨c, True.intro⟩, ?_, ?_⟩
      · intro c
        exact Subtype.ext rfl
      · intro c
        rfl
    rw [Nat.card_congr e, hfun]
  have hperp : ∀ c : Fin 1 → ZMod 2, Audit.A2000s1.codePerp c → c = 0 := by
    intro c hc
    unfold Audit.A2000s1.codePerp at hc
    have h0 : c 0 = 0 := by
      have h := hc (fun _ => 1)
      simp at h
      exact h
    funext ℓ
    have hℓ : ℓ = 0 := Subsingleton.elim ℓ 0
    simp [hℓ, h0]
  have hperp0 : Audit.A2000s1.codePerp 0 := by
    unfold Audit.A2000s1.codePerp
    intro u
    simp
  have hcondI0 : ∀ i : Fin 2, Audit.A2000s1.sSet i 0 ⊆ {ℓ | ∃ j : Fin 2, Audit.A2000s1.inI i j ∧ ℓ ∈ Audit.A2000s1.mSet j} := by
    intro i ℓ hℓ
    rcases hfin2 i with rfl | rfl
    · refine ⟨0, ?_, ?_⟩
      · intro k hk
        simp [hrep0] at hk
      · simp [Audit.A2000s1.mSet]
    · exfalso
      have hℓ2 : Ideal.span {(0 : ZMod 2)} = Ideal.span {(1 : ZMod 2)} := by
        have hh := hℓ
        simp only [Audit.A2000s1.sSet, Set.mem_setOf_eq, Pi.zero_apply, hrep1] at hh
        exact hh
      have h1mem : (1 : ZMod 2) ∈ Ideal.span {(1 : ZMod 2)} := by simp
      rw [← hℓ2] at h1mem
      have hcontra := hspan0 1 h1mem
      exact (show (1 : ZMod 2) ≠ 0 by decide) hcontra
  have hcondJ : ∀ c : Fin 1 → ZMod 2, ∀ i : Fin 2, Audit.A2000s1.sSet i c ⊆ {ℓ | ∃ j : Fin 2, Audit.A2000s1.inJ i j ∧ ℓ ∈ Audit.A2000s1.mSet j} := by
    intro c i ℓ hℓ
    rcases hfin2 i with rfl | rfl
    · refine ⟨0, ?_, ?_⟩
      · intro k hk
        simp [hrep0] at hk
      · simp [Audit.A2000s1.mSet]
    · refine ⟨0, ?_, ?_⟩
      · intro k hk
        rcases hfin2 k with rfl | rfl
        · simp [hrep0, hrep1] at hk
        · intro hle
          rw [hrep1, hrep0] at hle
          have h1mem : (1 : ZMod 2) ∈ Ideal.span {(1 : ZMod 2)} := by simp
          have hcontra := hspan0 1 (hle h1mem)
          exact (show (1 : ZMod 2) ≠ 0 by decide) hcontra
      · simp [Audit.A2000s1.mSet]
  have hbI : Audit.A2000s1.bCard Audit.A2000s1.inI Audit.A2000s1.codePerp = 1 := by
    unfold Audit.A2000s1.bCard
    have e : {c : Fin 1 → ZMod 2 // Audit.A2000s1.codePerp c ∧ ∀ i : Fin 2, Audit.A2000s1.sSet i c ⊆ {ℓ | ∃ j : Fin 2, Audit.A2000s1.inI i j ∧ ℓ ∈ Audit.A2000s1.mSet j}} ≃ Unit := by
      refine ⟨fun _ => (), fun _ => ⟨0, hperp0, hcondI0⟩, ?_, ?_⟩
      · intro x
        apply Subtype.ext
        show (0 : Fin 1 → ZMod 2) = x.1
        exact (hperp x.1 x.2.1).symm
      · intro x
        exact Subsingleton.elim _ _
    rw [Nat.card_congr e]
    simp
  have hbJ : Audit.A2000s1.bCard Audit.A2000s1.inJ Audit.A2000s1.codeWhole = 2 := by
    unfold Audit.A2000s1.bCard
    have e : {c : Fin 1 → ZMod 2 // Audit.A2000s1.codeWhole c ∧ ∀ i : Fin 2, Audit.A2000s1.sSet i c ⊆ {ℓ | ∃ j : Fin 2, Audit.A2000s1.inJ i j ∧ ℓ ∈ Audit.A2000s1.mSet j}} ≃ (Fin 1 → ZMod 2) := by
      refine ⟨fun c => c.1, fun c => ⟨c, True.intro, hcondJ c⟩, ?_, ?_⟩
      · intro x
        exact Subtype.ext rfl
      · intro c
        rfl
    rw [Nat.card_congr e, hfun]
  have hA : ¬ Audit.A2000.claim_1 := by
    have hcI : Audit.A2000.countI = 1 := by decide
    have hcJ : Audit.A2000.countJ = 2 := by decide
    have hfact : Audit.A2000.factor = 1 / 2 := by
      norm_num [Audit.A2000.factor, Audit.A2000.binaryCode]
    unfold Audit.A2000.claim_1
    rw [hcI, hcJ, hfact]
    norm_num
  have hB : ¬ Audit.A2000s1.claim_1 := by
    intro h
    unfold Audit.A2000s1.claim_1 at h
    rw [hbI, hbJ, hcode, hprod] at h
    norm_num at h
  constructor
  · intro h
    exact absurd h hA
  · intro h
    exact absurd h hB

end Sub.S2000s1
