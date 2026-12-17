import Mathlib
import Audit.A4028
import Audit.A4028s1

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S6084

-- A4028.claim_1 与 A4028s1.claim_1 的结构等价证明。
-- 两版定义的桥接：star/super/convex 三组 iff，再组合出 ↔。
-- 只用两组陈述的定义桥接，不依赖原模块自带的任何证明定理。

theorem a4028_star_iff (φ : ℝ → ℝ) :
    Audit.A4028s1.ssStarShaped φ ↔ Audit.A4028.starShapedRight φ := by
  constructor
  · intro h x hx v hv
    exact h v hv.1 hv.2 x hx
  · intro h ν hν0 hν1 x hx
    exact h hx ⟨hν0, hν1⟩

theorem a4028_super_iff (φ : ℝ → ℝ) :
    Audit.A4028s1.ssSuperAdditive φ ↔ Audit.A4028.superAddRight φ := by
  constructor
  · intro h x y hx hy
    exact h x hx y hy
  · intro h x hx y hy
    exact h hx hy

theorem a4028_convex_iff (φ : ℝ → ℝ) :
    Audit.A4028s1.ssConvex φ ↔ ConvexOn ℝ (Set.Ici (0 : ℝ)) φ := by
  constructor
  · intro h
    constructor
    · exact convex_Ici 0
    · intro x hx y hy a b ha hb hab
      have ha1 : a ≤ 1 := by linarith
      have hh := h x (Set.mem_Ici.mp hx) y (Set.mem_Ici.mp hy) a ha ha1
      have hb_eq : b = 1 - a := by linarith
      rw [← hb_eq] at hh
      simpa [smul_eq_mul] using hh
  · intro h
    intro x hx y hy ν hν0 hν1
    have hh := h.2 (Set.mem_Ici.mpr hx) (Set.mem_Ici.mpr hy) hν0 (sub_nonneg.mpr hν1)
      (show ν + (1 - ν) = 1 by ring)
    simpa [smul_eq_mul] using hh

theorem solution : Audit.A4028.claim_1 ↔ Audit.A4028s1.claim_1 := by
  constructor
  · intro h
    constructor
    · intro φ hss
      have hssOrig : Audit.A4028.starShapedRight φ := (a4028_star_iff φ).mp hss
      have hsupOrig := (h φ).2 hssOrig
      exact (a4028_super_iff φ).mpr hsupOrig
    · intro φ h0 hc
      have hcOn : ConvexOn ℝ (Set.Ici (0 : ℝ)) φ := (a4028_convex_iff φ).mp hc
      have hstar : Audit.A4028.starShapedRight φ := (h φ).1 hcOn h0
      exact (a4028_star_iff φ).mpr hstar
  · intro h
    intro g
    constructor
    · intro hcOn h0
      have hc : Audit.A4028s1.ssConvex g := (a4028_convex_iff g).mpr hcOn
      have hstar := h.2 g h0 hc
      exact (a4028_star_iff g).mp hstar
    · intro hstarOrig
      have hstar : Audit.A4028s1.ssStarShaped g := (a4028_star_iff g).mpr hstarOrig
      have hsup := h.1 g hstar
      exact (a4028_super_iff g).mp hsup

end Sub.S6084
