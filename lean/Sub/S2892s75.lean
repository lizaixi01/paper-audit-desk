import Mathlib
import Audit.A2892
import Audit.A2892s75

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2892s75

theorem solution : Audit.A2892.claim_75 ↔ Audit.A2892s75.claim_1 := by
  constructor
  · intro h1 n C D hC hD hn
    have h75 := h1 n C D (by omega) hC hD
    ext ⟨f, g, l, x, y⟩
    have hm : (⟨f, g, l, x, y⟩ : Audit.A2892.MxT) ∈ Audit.A2892.mxOrd 1 C D ↔
        (⟨f, g, l, x, y⟩ : Audit.A2892.MxT) ∈ Audit.A2892.mxOrd n C D := by
      rw [h75]
    have hL : ((f, g, l, x, y) : ℤ × ℤ × ℤ × ℤ × ℤ) ∈ Audit.A2892s75.Qset C D ↔
        (⟨f, g, l, x, y⟩ : Audit.A2892.MxT) ∈ Audit.A2892.mxOrd 1 C D := by
      simp [Audit.A2892s75.Qset, Audit.A2892s75.Qmem, Audit.A2892.mxOrd,
        Audit.A2892.mxDisc, Audit.A2892.mxVal, Audit.A2892s75.quadEvalZ,
        Int.isCoprime_iff_gcd_eq_one]
    have hR : ((f, g, l, x, y) : ℤ × ℤ × ℤ × ℤ × ℤ) ∈ Audit.A2892s75.Qnset n C D ↔
        (⟨f, g, l, x, y⟩ : Audit.A2892.MxT) ∈ Audit.A2892.mxOrd n C D := by
      constructor
      · intro ht
        unfold Audit.A2892s75.Qnset Audit.A2892s75.Qnmem at ht
        obtain ⟨a, b, gg, r, s, ht_eq, hf, hl, hdisc, hgcd, hval⟩ := ht
        simp only [Prod.mk.injEq] at ht_eq
        obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := ht_eq
        simp only [Audit.A2892.mxOrd, Set.mem_setOf_eq, Audit.A2892.mxDisc,
          Audit.A2892.mxVal]
        refine ⟨hf, hl, hdisc, ⟨a, rfl⟩, ⟨s, rfl⟩, ?_, ?_⟩
        · rw [Int.isCoprime_iff_gcd_eq_one]
          exact hgcd
        · exact hval
      · intro hm2
        simp only [Audit.A2892.mxOrd, Set.mem_setOf_eq, Audit.A2892.mxDisc,
          Audit.A2892.mxVal] at hm2
        obtain ⟨hf, hl, hdisc, hfdvd, hydvd, hcop, hval⟩ := hm2
        obtain ⟨a, rfl⟩ := hfdvd
        obtain ⟨s, rfl⟩ := hydvd
        simp only [Audit.A2892s75.Qnset, Set.mem_setOf_eq, Audit.A2892s75.Qnmem]
        refine ⟨a, g, l, x, s, rfl, hf, hl, hdisc, ?_, hval⟩
        exact Int.isCoprime_iff_gcd_eq_one.mp hcop
    exact hL.trans (hm.trans hR.symm)
  · intro h1 n C D hn hC hD
    have hQ := h1 n C D hC hD (by omega)
    ext ⟨f, g, l, x, y⟩
    have hm : ((f, g, l, x, y) : ℤ × ℤ × ℤ × ℤ × ℤ) ∈ Audit.A2892s75.Qset C D ↔
        ((f, g, l, x, y) : ℤ × ℤ × ℤ × ℤ × ℤ) ∈ Audit.A2892s75.Qnset n C D := by
      rw [hQ]
    have hL : ((f, g, l, x, y) : ℤ × ℤ × ℤ × ℤ × ℤ) ∈ Audit.A2892s75.Qset C D ↔
        (⟨f, g, l, x, y⟩ : Audit.A2892.MxT) ∈ Audit.A2892.mxOrd 1 C D := by
      simp [Audit.A2892s75.Qset, Audit.A2892s75.Qmem, Audit.A2892.mxOrd,
        Audit.A2892.mxDisc, Audit.A2892.mxVal, Audit.A2892s75.quadEvalZ,
        Int.isCoprime_iff_gcd_eq_one]
    have hR : ((f, g, l, x, y) : ℤ × ℤ × ℤ × ℤ × ℤ) ∈ Audit.A2892s75.Qnset n C D ↔
        (⟨f, g, l, x, y⟩ : Audit.A2892.MxT) ∈ Audit.A2892.mxOrd n C D := by
      constructor
      · intro ht
        unfold Audit.A2892s75.Qnset Audit.A2892s75.Qnmem at ht
        obtain ⟨a, b, gg, r, s, ht_eq, hf, hl, hdisc, hgcd, hval⟩ := ht
        simp only [Prod.mk.injEq] at ht_eq
        obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := ht_eq
        simp only [Audit.A2892.mxOrd, Set.mem_setOf_eq, Audit.A2892.mxDisc,
          Audit.A2892.mxVal]
        refine ⟨hf, hl, hdisc, ⟨a, rfl⟩, ⟨s, rfl⟩, ?_, ?_⟩
        · rw [Int.isCoprime_iff_gcd_eq_one]
          exact hgcd
        · exact hval
      · intro hm2
        simp only [Audit.A2892.mxOrd, Set.mem_setOf_eq, Audit.A2892.mxDisc,
          Audit.A2892.mxVal] at hm2
        obtain ⟨hf, hl, hdisc, hfdvd, hydvd, hcop, hval⟩ := hm2
        obtain ⟨a, rfl⟩ := hfdvd
        obtain ⟨s, rfl⟩ := hydvd
        simp only [Audit.A2892s75.Qnset, Set.mem_setOf_eq, Audit.A2892s75.Qnmem]
        refine ⟨a, g, l, x, s, rfl, hf, hl, hdisc, ?_, hval⟩
        exact Int.isCoprime_iff_gcd_eq_one.mp hcop
    exact hL.symm.trans (hm.trans hR)

end Sub.S2892s75
