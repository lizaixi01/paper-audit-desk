import Audit.A2581
import Audit.A2581s6
import Mathlib.Data.Set.Basic
import Mathlib.Data.Nat.Basic
import Mathlib.Data.List.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FinCases

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S11346

open Audit.A2581 Audit.A2581s6

private theorem satIff (n : ℕ) (x : Val) : SatisfiesFn n x ↔ Fn n x := by
  constructor
  · intro h a b c t
    obtain ⟨⟨ha,hb,hc,e⟩,an,bn,cn⟩ := t
    simpa only [pairCl, Bool.not_eq_true] using
      h a b c ⟨ha,an,hb,bn,hc,cn,e⟩
  · intro h a b c t
    obtain ⟨ha,an,hb,bn,hc,cn,e⟩ := t
    simpa only [pairCl, Bool.not_eq_true] using
      h a b c ⟨⟨ha,hb,hc,e⟩,an,bn,cn⟩

private theorem colourIff (n : ℕ) (x : Val) :
    Free n x ↔ NoPythInPart (Audit.A2581s6.PosPart n x) ∧ NoPythInPart (Audit.A2581s6.NegPart n x) := by
  constructor
  · intro h
    constructor <;> intro a b c e m <;>
      exact h a b c ⟨⟨m.1.1,m.2.1.1,m.2.2.1,e⟩,m.1.2.1,m.2.1.2.1,m.2.2.2.1⟩
        ⟨m.1.2.2.trans m.2.1.2.2.symm,m.2.1.2.2.trans m.2.2.2.2.symm⟩
  · rintro ⟨hp,hq⟩ a b c ⟨⟨ha,hb,hc,e⟩,an,bn,cn⟩ ⟨ab,bc⟩
    cases hx : x c with
    | false => exact hq a b c e ⟨⟨ha,an,ab.trans (bc.trans hx)⟩,⟨hb,bn,bc.trans hx⟩,⟨hc,cn,hx⟩⟩
    | true => exact hp a b c e ⟨⟨ha,an,ab.trans (bc.trans hx)⟩,⟨hb,bn,bc.trans hx⟩,⟨hc,cn,hx⟩⟩

private theorem partsIff (n : ℕ) :
    (∃ x : Val, NoPythInPart (Audit.A2581s6.PosPart n x) ∧ NoPythInPart (Audit.A2581s6.NegPart n x)) ↔
      PartitionWithoutPyth n := by
  classical
  constructor
  · rintro ⟨x,hx⟩
    refine ⟨Audit.A2581s6.PosPart n x,Audit.A2581s6.NegPart n x,?_,?_,hx⟩
    · intro i
      cases h : x i <;> simp [Audit.A2581s6.PosPart,Audit.A2581s6.NegPart,h]
    · rintro i ⟨a,b⟩
      exact Bool.noConfusion (a.2.2.symm.trans b.2.2)
  · rintro ⟨P,Q,cover,disj,hp,hq⟩
    let x : Val := fun i => decide (i ∈ P)
    have ep : Audit.A2581s6.PosPart n x = P := by
      ext i
      constructor
      · intro hi
        simpa [x] using hi.2.2
      · intro hi
        obtain ⟨hl,hr⟩ := (cover i).mp (.inl hi)
        exact ⟨hl,hr,by simp [x,hi]⟩
    have eq : Audit.A2581s6.NegPart n x = Q := by
      ext i
      constructor
      · intro hi
        rcases (cover i).mpr ⟨hi.1,hi.2.1⟩ with h|h
        · have ht : x i = true := by simp [x,h]
          exact Bool.noConfusion (ht.symm.trans hi.2.2)
        · exact h
      · intro hi
        obtain ⟨hl,hr⟩ := (cover i).mp (.inr hi)
        have hn : i ∉ P := fun k => disj i ⟨k,hi⟩
        exact ⟨hl,hr,by simp [x,hn]⟩
    refine ⟨x,?_⟩
    rw [ep,eq]
    exact ⟨hp,hq⟩

theorem solution : Audit.A2581.claim_6 ↔ Audit.A2581s6.claim_1 := by
  constructor
  · intro h n
    have tr (x : Val) := (satIff n x).trans ((h n x).trans (colourIff n x))
    refine ⟨(exists_congr tr).trans (partsIff n),tr,?_⟩
    intro x i hi
    simp [Audit.A2581s6.PosPart,Audit.A2581s6.NegPart,hi.1,hi.2]
  · intro h n x
    exact (satIff n x).symm.trans (((h n).2.1 x).trans (colourIff n x).symm)

end Sub.S11346
