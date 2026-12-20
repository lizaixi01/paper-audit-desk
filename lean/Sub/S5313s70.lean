import Mathlib
import Audit.A5313
import Audit.A5313s70

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S5313s70

-- Revalidation of the structural proof in Sub.S8444 originally submitted by ysuny1172.
open Audit.A5313
open Audit.A5313s70 (a)

theorem inv (x : U) : (rm42_aleph x).val=a x.val := by
  rcases x.property.1.eq_or_lt with h|h
  · have e : x=0 := Subtype.ext h.symm
    subst x
    simp [rm42_aleph,a]
  have e : x ≠ 0 := fun r => h.ne (congrArg Subtype.val r).symm
  rw [rm42_aleph,ite_eq_right e,a,ite_eq_left h]
  ring

theorem printed (x y : U) :
    (rm42_D_printed x y).val =
    (if 0 < x.val then (x.val+y.val-x.val*y.val+1)/2 else 1-x.val+x.val*y.val) := by
  rcases x.property.1.eq_or_lt with h|h
  · have e : x=0 := Subtype.ext h.symm
    rw [rm42_D_printed,ite_eq_left e,ite_eq_right (not_lt_of_ge h.ge)]
    rfl
  have e : x ≠ 0 := fun r => h.ne (congrArg Subtype.val r).symm
  rw [rm42_D_printed,ite_eq_right e,ite_eq_left h]

theorem bridge (x y : U) :
    rm42_IRC (rm42_aleph x) y=rm42_D_printed x y ↔
    1-a x.val+a x.val*y.val=1-(1-y.val)*a x.val ∧
      1-(1-y.val)*a x.val=(if 0 < x.val then (x.val+y.val-x.val*y.val+1)/2
        else 1-x.val+x.val*y.val) := by
  rw [Subtype.ext_iff,printed,←inv]
  exact ⟨fun e => ⟨by ring,Eq.trans (by simp only [rm42_IRC]; ring) e⟩,fun h => h.1.trans h.2⟩

set_option maxHeartbeats 100000 in
theorem solution : Audit.A5313.claim_70 ↔ Audit.A5313s70.claim_1 := by
  constructor
  · intro h x y u v s t
    exact (bridge ⟨x,u,v⟩ ⟨y,s,t⟩).mp (h _ _)
  intro h x y
  exact (bridge x y).mpr (h _ _ x.property.1 x.property.2 y.property.1 y.property.2)

end Sub.S5313s70
