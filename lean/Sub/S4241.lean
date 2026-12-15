import Audit.A4150
import Audit.A4150s2

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S4241

open scoped Classical

theorem normOn_to_tnormOn2 {L : Type} [Lattice L] {a b : L} {T : L → L → L}
    (h : Audit.A4150.NormOn (Audit.A4150.opInterval a b) b T) :
    Audit.A4150s2.tnormOn L a b T := by
  refine ⟨h.closed, h.comm, h.assoc, ?_, h.unit⟩
  intro x y z hx hy hz hxy
  exact (h.mono hx hy hz hxy).1

theorem tnormOn_to_normOn2 {L : Type} [Lattice L] {a b : L} {T : L → L → L}
    (h : Audit.A4150s2.tnormOn L a b T) :
    Audit.A4150.NormOn (Audit.A4150.opInterval a b) b T := by
  refine ⟨⟨h.1, h.2.1, h.2.2.1, ?_⟩, h.2.2.2.2⟩
  · intro x y z hx hy hz hxy
    constructor
    · exact h.2.2.2.1 x y z hx hy hz hxy
    · rw [h.2.1 z x hz hx, h.2.1 z y hz hy]
      exact h.2.2.2.1 x y z hx hy hz hxy

theorem sum31_eq_ordinalSum2 {L : Type} [Lattice L] [BoundedOrder L] (a : L)
    (f g : L → L → L) :
    Audit.A4150.sum31 a f g = Audit.A4150s2.ordinalSum L a f g := by
  funext x y
  simp [Audit.A4150.sum31, Audit.A4150s2.ordinalSum, Audit.A4150.opInterval,
    Audit.A4150s2.interval]

theorem isSum31_iff_isOrdinalSum2 {L : Type} [Lattice L] [BoundedOrder L] (a : L)
    (f g H : L → L → L) :
    Audit.A4150.isSum31 a f g H ↔ Audit.A4150s2.isOrdinalSum L a f g H := by
  simp only [Audit.A4150.isSum31, Audit.A4150s2.isOrdinalSum, Audit.A4150.above,
    Audit.A4150.below, Audit.A4150.opInterval, Audit.A4150s2.interval,
    le_top, true_and, bot_le, and_true, and_imp]
  constructor
  · intro h
    exact ⟨fun x y => (h x y).1, fun x y => (h x y).2.1, fun x y => (h x y).2.2⟩
  · intro h x y
    exact ⟨h.1 x y, h.2.1 x y, h.2.2 x y⟩

theorem above_eq_interval2 {L : Type} [Lattice L] [BoundedOrder L] (a : L) :
    Audit.A4150.above a = Audit.A4150.opInterval a ⊤ := by
  funext x
  simp [Audit.A4150.above, Audit.A4150.opInterval]

theorem below_eq_interval2 {L : Type} [Lattice L] [BoundedOrder L] (a : L) :
    Audit.A4150.below a = Audit.A4150.opInterval ⊥ a := by
  funext x
  simp [Audit.A4150.below, Audit.A4150.opInterval]

theorem solution : Audit.A4150.claim_2 ↔ Audit.A4150s2.claim_1 := by
  refine Iff.intro ?_ ?_
  · intro h L _ _ a ha hb f g hf hg
    have hf' : Audit.A4150.NormOn (Audit.A4150.above a) ⊤ f := by
      rw [above_eq_interval2]
      exact tnormOn_to_normOn2 hf
    have hg' : Audit.A4150.NormOn (Audit.A4150.below a) a g := by
      rw [below_eq_interval2]
      exact tnormOn_to_normOn2 hg
    have hs := h L a ⟨ha, hb⟩ f g hf' hg'
    rw [sum31_eq_ordinalSum2] at hs
    exact (isSum31_iff_isOrdinalSum2 a f g _).mp hs
  · intro h L _ _ a ha f g hf hg
    rw [above_eq_interval2] at hf
    rw [below_eq_interval2] at hg
    have hs := h L a ha.1 ha.2 f g (normOn_to_tnormOn2 hf) (normOn_to_tnormOn2 hg)
    rw [← sum31_eq_ordinalSum2] at hs
    exact (isSum31_iff_isOrdinalSum2 a f g _).mpr hs

end Sub.S4241
