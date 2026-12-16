import Mathlib
import Audit.A5169
import Audit.A5169s16

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S5207

open Audit.A5169 Audit.A5169s16

theorem solution : Audit.A5169.claim_16 ↔ Audit.A5169s16.claim_1 := by
  have pp {L : Type} (f : L → EReal) (x z : L) :
      properPart (Set.range f) (f x) (f z) ↔ addPart f (f x) (f z) := by
    constructor
    · rintro ⟨_, _, hx, hz, b, ⟨w, rfl⟩, h⟩
      exact ⟨hx, hz, w, h⟩
    · rintro ⟨hx, hz, w, h⟩
      exact ⟨⟨x,rfl⟩, ⟨z,rfl⟩, hx, hz, f w, ⟨w,rfl⟩, h⟩
  have band (t p q : EReal) : pairDown t p q ↔ bothBandD t p q := by
    simp only [pairDown, bothBandD, inDown, loBandD, ge_iff_le, and_comm]
  have core (L : Type) [Lattice L] [BoundedOrder L] (b a c : L) (f : L → EReal) :
      (upAssumptions f b a c ∨ downAssumptions f b a c) ↔
        b ≤ a ∧ a ≤ c ∧ (fullA f b a ∨ fullAD f b a) := by
    unfold upAssumptions downAssumptions commonTest downClosure
    simp only [pp, band]
    constructor
    · rintro (⟨l,r,i,m,z,h,k,u,v,w⟩ | ⟨l,r,i,m,z,h,k,u,v,w⟩)
      · exact ⟨l,r,Or.inl ⟨⟨i,m,z, fun x y => ⟨fun d => ⟨h x y d,k x y d⟩,u x y⟩⟩,
          fun x y => ⟨v x y,w x y⟩⟩⟩
      · refine ⟨l,r,Or.inr ⟨⟨i,m,z, fun x y => ⟨fun d => ⟨h x y d,k x y d⟩,
          fun j o p => u x y p o j⟩⟩, fun x y => ⟨?_,?_⟩⟩⟩
        · rintro (d | ⟨j,o,p⟩)
          · exact v x y (.inl d)
          · exact v x y (.inr ⟨p,o,j⟩)
        · exact fun j o p q s t => w x y o j q p t s
    · rintro ⟨l,r,⟨⟨i,m,z,h⟩,k⟩ | ⟨⟨i,m,z,h⟩,k⟩⟩
      · exact Or.inl ⟨l,r,i,m,z,fun x y d => ((h x y).1 d).1,
          fun x y d => ((h x y).1 d).2, fun x y => (h x y).2,
          fun x y => (k x y).1, fun x y => (k x y).2⟩
      · refine Or.inr ⟨l,r,i,m,z,fun x y d => ((h x y).1 d).1,
          fun x y d => ((h x y).1 d).2, fun x y j o p => (h x y).2 p o j, ?_, ?_⟩
        · rintro x y (d | ⟨j,o,p⟩)
          · exact (k x y).1 (.inl d)
          · exact (k x y).1 (.inr ⟨p,o,j⟩)
        · exact fun x y j o p q s t => (k x y).2 o j q p t s
  unfold Audit.A5169.claim_16 Audit.A5169s16.claim_1
  simp only [core]

end Sub.S5207
