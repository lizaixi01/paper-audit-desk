import Audit.A4985
import Audit.A4985s16

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S5043

open Audit.A4985s16

-- Put the whole original lattice in one interior slice, even when its
-- designated cut is an endpoint. Comparisons inside the slice are exact.
def interiorCopy {L : Type} (x : L) : L × Bool × Bool := (x, false, true)

variable {L : Type} [Lattice L]

theorem copyNotBot [BoundedOrder L] (x : L) : interiorCopy x ≠ ⊥ := by
  intro h
  have bad : true = false := congrArg (fun t : L × Bool × Bool => t.2.2) h
  cases bad

theorem copyNotTop [BoundedOrder L] (x : L) : interiorCopy x ≠ ⊤ := by
  intro h
  have bad : false = true := congrArg (fun t : L × Bool × Bool => t.2.1) h
  cases bad

theorem copyLe {x y : L} : interiorCopy x ≤ interiorCopy y ↔ x ≤ y :=
  ⟨fun h => h.1, fun h => ⟨h, le_rfl⟩⟩

theorem copyLt {x y : L} : interiorCopy x < interiorCopy y ↔ x < y := by
  simp only [lt_iff_le_not_ge, copyLe]

theorem solution : Audit.A4985.claim_16 ↔ Audit.A4985s16.claim_1 := by
  constructor
  · intro h X _ _
    constructor
    · intro r e _ _ he q
      rcases (h X e r e he le_rfl).1 q with a | b | c | d | i | j
      · exact .inl (.inl a)
      · exact .inl (.inr b)
      · exact .inr (.inl c)
      · exact .inr (.inr (.inl d))
      · exact .inr (.inr (.inr (.inl i)))
      · exact .inr (.inr (.inr (.inr ⟨j, le_top⟩)))
    · intro s e _ _ he p
      rcases (h X e e s le_rfl he).2 p with a | b | c | d | i | j
      · exact .inl (.inl a)
      · exact .inl (.inr b)
      · exact .inr (.inl c)
      · exact .inr (.inr (.inl d))
      · exact .inr (.inr (.inr (.inl i)))
      · exact .inr (.inr (.inr (.inr ⟨bot_le, j⟩)))
  · intro h X _ _ e r s he hs
    obtain ⟨lower, upper⟩ := h (X × Bool × Bool)
    constructor
    · intro q
      by_cases hq : q = ⊥
      · exact .inr (.inr (.inl hq))
      have t := lower (interiorCopy r) (interiorCopy e) (copyNotBot r) (copyNotTop r)
        (copyLe.mpr he) (interiorCopy q)
      simp only [rangeMixed, rangeBoth, rangeIncomp, copyLe, copyLt] at t
      rcases t with ((⟨_, a⟩ | b) | c) | d | f | i | j
      · exact .inl (.inl ⟨bot_lt_iff_ne_bot.mpr hq, a⟩)
      · exact .inl (.inr b)
      · exact .inr (.inl c)
      · exact (copyNotBot q d).elim
      · exact .inr (.inr (.inr (.inl f)))
      · exact .inr (.inr (.inr (.inr (.inl i))))
      · exact .inr (.inr (.inr (.inr (.inr j.1))))
    · intro p
      by_cases hp : p = ⊤
      · exact .inr (.inr (.inl hp))
      have t := upper (interiorCopy s) (interiorCopy e) (copyNotBot s) (copyNotTop s)
        (copyLe.mpr hs) (interiorCopy p)
      simp only [rangeMixed, rangeBoth, rangeIncomp, copyLe, copyLt] at t
      rcases t with ((⟨a, _⟩ | b) | c) | d | f | i | j
      · exact .inl (.inl ⟨a, lt_top_iff_ne_top.mpr hp⟩)
      · exact .inl (.inr b)
      · exact .inr (.inl c)
      · exact (copyNotTop p d).elim
      · exact .inr (.inr (.inr (.inl f)))
      · exact .inr (.inr (.inr (.inr (.inl i))))
      · exact .inr (.inr (.inr (.inr (.inr j.2))))

end Sub.S5043
