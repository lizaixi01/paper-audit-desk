import Mathlib
import Audit.A5463
import Audit.A5463s10

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S5463s10

-- Revalidation of the structural proof in Sub.S8480 originally submitted by ysuny1172.
open Audit.A5463
open Audit.A5463s10 (Ops)

variable {L X Y : Type} [CompleteLattice L]
def old (o : Ops L) : Res L := ⟨o.m,o.res,o.ab,o.assoc,o.one,fun {_ _ _} => o.adj _ _ _⟩
def newOps (r : Res L) : Ops L := ⟨r.mul,r.imp,r.comm,r.assoc,r.unit,fun _ _ _ => r.adj⟩

theorem surj (r : Res L) (p : X → Y → L) (S : Set X) :
    Function.Surjective (inclRows r p S) ↔
    ∀ w, clK r p w = w → ∃ a, clK r (frows p S) a = a ∧
      backK r p (toK r (frows p S) a) = w := by
  have h (x : Fixed (clK r (frows p S))) :
      backK r p (toK r (frows p S) x.val)=(inclRows r p S x).val := by
    unfold frows
    rw [toK_pad]
    rfl
  constructor
  · intro e w g
    obtain ⟨x,t⟩ := e ⟨w,g⟩
    exact ⟨x.val,x.property,(h x).trans (congrArg Subtype.val t)⟩
  intro e y
  obtain ⟨x,b,d⟩ := e y.val y.property
  exact ⟨⟨x,b⟩,Subtype.ext ((h ⟨x,b⟩).symm.trans d)⟩

set_option maxHeartbeats 100000 in
theorem solution : Audit.A5463.claim_10 ↔ Audit.A5463s10.claim_1 := by
  constructor
  · intro h L _ o X Y p S
    obtain ⟨r,g,d,_⟩ := h (old o) p S
    have s := g.trans funext_iff
    exact ⟨r,r.symm.trans s,s.symm.trans (d.trans (surj _ _ _))⟩
  intro h L X Y _ r p S
  obtain ⟨a,b,c⟩ := h L (newOps r) X Y p S
  have u := a.trans b
  have v := (u.trans c).trans (surj r p S).symm
  have e : Function.LeftInverse (projectRows r p S) (inclRows r p S) := rows_section r p S
  refine ⟨a,?_,v,v.trans ⟨fun z => ⟨⟨e.injective,z⟩,rows_iso r p S⟩,fun y => y.1.2⟩⟩
  exact u.trans funext_iff.symm

end Sub.S5463s10
