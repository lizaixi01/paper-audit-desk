import Mathlib
import Audit.A2504
import Audit.A2504s1

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2504s1

private theorem fin_sub_one_eq {n : ℕ} (hn : 0 < n) [NeZero n] (i : Fin n) :
    i - 1 = ⟨(i.val + n - 1) % n, Nat.mod_lt _ hn⟩ := by
  by_cases h1 : n = 1
  · subst h1
    apply Fin.ext
    have hi := (i - 1).isLt
    have hj : (i.val + 1 - 1) % 1 < 1 := Nat.mod_lt _ Nat.zero_lt_one
    omega
  · have hn1 : 1 < n := by omega
    rw [sub_eq_iff_eq_add]
    apply Fin.ext
    simp only [Fin.val_add]
    have hone : (1 : Fin n).val = 1 := by
      simp only [Fin.val_one', Nat.mod_eq_of_lt hn1]
    rw [hone, Nat.mod_add_mod]
    have h2 : i.val + n - 1 + 1 = i.val + n := by omega
    rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]

private theorem dcShift_eq_doubleCyclicShift {r s : ℕ} (hr : 0 < r) (hs : 0 < s)
    [NeZero r] [NeZero s] (c : (Fin r → ZMod 4) × (Fin s → ZMod 4)) :
    Audit.A2504.dcShift c = Audit.A2504s1.doubleCyclicShift r s hr hs c := by
  apply Prod.ext
  · funext i
    exact congrArg c.1 (fin_sub_one_eq hr i)
  · funext j
    exact congrArg c.2 (fin_sub_one_eq hs j)

theorem solution : Audit.A2504.claim_1 ↔ Audit.A2504s1.claim_1 := by
  constructor
  · intro h r s hr hs hor hos C hC
    haveI : NeZero r := ⟨Nat.ne_of_gt hr⟩
    haveI : NeZero s := ⟨Nat.ne_of_gt hs⟩
    rcases hC with ⟨⟨M, hM⟩, hshift⟩
    have hM_cyc : Audit.A2504.isDoubleCyclic M := by
      intro c hc
      have hc' : c ∈ C := by
        rw [← hM]
        exact SetLike.mem_coe.mpr hc
      have hs' := hshift c hc'
      rw [← dcShift_eq_doubleCyclicShift hr hs, ← hM] at hs'
      exact SetLike.mem_coe.mp hs'
    have hdual := h r s hor hos M hM_cyc
    have hdual_eq : (Audit.A2504.dcDual M : Set _) = Audit.A2504s1.dualDoubleCode C := by
      ext c'
      rw [SetLike.mem_coe]
      change (∀ c ∈ M, Audit.A2504.dcDot c c' = 0) ↔
        (∀ c ∈ C, Audit.A2504s1.doubleInner c c' = 0)
      constructor
      · intro hc' c hc
        rw [← hM] at hc
        exact hc' c (SetLike.mem_coe.mp hc)
      · intro hc' c hc
        apply hc' c
        rw [← hM]
        exact SetLike.mem_coe.mpr hc
    refine ⟨⟨Audit.A2504.dcDual M, hdual_eq⟩, ?_⟩
    intro c hc
    rw [← hdual_eq, SetLike.mem_coe] at hc ⊢
    rw [← dcShift_eq_doubleCyclicShift hr hs]
    exact hdual c hc
  · intro h r s _ _ hor hos M hM
    have hr : 0 < r := NeZero.pos r
    have hs : 0 < s := NeZero.pos s
    have hC : Audit.A2504s1.IsDoubleCyclicCode r s hr hs (M : Set _) := by
      refine ⟨⟨M, rfl⟩, ?_⟩
      intro c hc
      rw [← dcShift_eq_doubleCyclicShift hr hs]
      exact SetLike.mem_coe.mpr (hM c (SetLike.mem_coe.mp hc))
    have hdual := (h r s hr hs hor hos (M : Set _) hC).2
    intro c hc
    have hmem : c ∈ Audit.A2504s1.dualDoubleCode (M : Set _) := by
      intro x hx
      exact hc x (SetLike.mem_coe.mp hx)
    have hshift := hdual c hmem
    rw [← dcShift_eq_doubleCyclicShift hr hs] at hshift
    intro x hx
    exact hshift x (SetLike.mem_coe.mpr hx)

end Sub.S2504s1
