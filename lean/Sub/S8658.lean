import Mathlib
import Audit.A5510
import Audit.A5510s1

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8658

-- 两版都把模糊数写成 [0,1] 上的函数，定义逐字对应、仅改名：
-- fp52_IsFuzzyNumber <-> FnFuzzy，fp52_IsLRPair <-> FnLRPair，fp52_uLeft <-> fnLeft 等。
-- 结构字段名相同，故用字段转换即可建立等价。

def fuzzyToFn (u : ℝ → ℝ) (h : Audit.A5510.fp52_IsFuzzyNumber u) : Audit.A5510s1.FnFuzzy u where
  mem_Icc := h.mem_Icc
  normal := h.normal
  convex := h.convex
  usc := h.usc
  compact_support := h.compact_support

def fnToFuzzy (u : ℝ → ℝ) (h : Audit.A5510s1.FnFuzzy u) : Audit.A5510.fp52_IsFuzzyNumber u where
  mem_Icc := h.mem_Icc
  normal := h.normal
  convex := h.convex
  usc := h.usc
  compact_support := h.compact_support

def pairToFn (f g : ℝ → ℝ) (h : Audit.A5510.fp52_IsLRPair f g) : Audit.A5510s1.FnLRPair f g where
  mem_Icc_f := h.mem_Icc_f
  mem_Icc_g := h.mem_Icc_g
  usc_f := h.usc_f
  usc_g := h.usc_g
  mono_f := h.mono_f
  anti_g := h.anti_g
  exists_zeros := h.exists_zeros
  max_eq_one := h.max_eq_one

def fnToPair (f g : ℝ → ℝ) (h : Audit.A5510s1.FnLRPair f g) : Audit.A5510.fp52_IsLRPair f g where
  mem_Icc_f := h.mem_Icc_f
  mem_Icc_g := h.mem_Icc_g
  usc_f := h.usc_f
  usc_g := h.usc_g
  mono_f := h.mono_f
  anti_g := h.anti_g
  exists_zeros := h.exists_zeros
  max_eq_one := h.max_eq_one

theorem solution : Audit.A5510.claim_1 ↔ Audit.A5510s1.claim_1 := by
  constructor
  · intro H
    rcases H with ⟨H1, H2⟩
    constructor
    · intro u hu
      have hu' : Audit.A5510.fp52_IsFuzzyNumber u := fnToFuzzy u hu
      have R := H1 u hu'
      exact ⟨pairToFn (Audit.A5510s1.fnLeft u) (Audit.A5510s1.fnRight u) R.1,
        R.2.1, R.2.2.1, R.2.2.2⟩
    · intro f g hp
      have hp' : Audit.A5510.fp52_IsLRPair f g := fnToPair f g hp
      rcases H2 f g hp' with ⟨⟨u0, hu0, huniq⟩, hrest⟩
      constructor
      · refine ⟨u0, ⟨fuzzyToFn u0 hu0.1, hu0.2⟩, ?_⟩
        intro y hy
        exact huniq y ⟨fnToFuzzy y hy.1, hy.2⟩
      · intro u hu hP
        have hu' : Audit.A5510.fp52_IsFuzzyNumber u := fnToFuzzy u hu
        exact hrest u hu' hP
  · intro H
    rcases H with ⟨H1, H2⟩
    constructor
    · intro u hu
      have hu' : Audit.A5510s1.FnFuzzy u := fuzzyToFn u hu
      have R := H1 u hu'
      exact ⟨fnToPair (Audit.A5510.fp52_uLeft u) (Audit.A5510.fp52_uRight u) R.1,
        R.2.1, R.2.2.1, R.2.2.2⟩
    · intro f g hp
      have hp' : Audit.A5510s1.FnLRPair f g := pairToFn f g hp
      rcases H2 f g hp' with ⟨⟨u0, hu0, huniq⟩, hrest⟩
      constructor
      · refine ⟨u0, ⟨fnToFuzzy u0 hu0.1, hu0.2⟩, ?_⟩
        intro y hy
        exact huniq y ⟨fuzzyToFn y hy.1, hy.2⟩
      · intro u hu hP
        have hu' : Audit.A5510s1.FnFuzzy u := fuzzyToFn u hu
        exact hrest u hu' hP

end Sub.S8658
