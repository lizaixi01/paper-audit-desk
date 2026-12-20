import Mathlib
import Audit.A5463
import Audit.A5463s1

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S5463s1

-- Revalidation of the structural proof in Sub.S8479 originally submitted by ysuny1172.
open Audit.A5463
open Audit.A5463s1 (Ops)

variable {L X Y : Type} [CompleteLattice L]
def old (o : Ops L) : Res L := ⟨o.m,o.res,o.ab,o.assoc,o.one,fun {_ _ _} => o.adj _ _ _⟩
def newOps (r : Res L) : Ops L := ⟨r.mul,r.imp,r.comm,r.assoc,r.unit,fun _ _ _ => r.adj⟩

theorem full {r : Res L} {d : X → X → L} (o : LOrd r d) :
    HasSups r d ↔ CompleteLOrd r d :=
  ⟨fun s => ⟨o,s,(sup_iff_inf r d o).mp s⟩,fun c => c.2.1⟩

set_option maxHeartbeats 100000 in
theorem solution : Audit.A5463.claim_1 ↔ Audit.A5463s1.claim_1 := by
  constructor
  · intro h L _ o X d a c m g t
    obtain ⟨_,e,v⟩ := h (old o) d a c ⟨m,g,t⟩
    exact ⟨fun x y b => e.law x ⟨y,b⟩,fun s =>
      (v ((full (r:=old o) (d:=d) a).mp s)).2.1⟩
  intro h L U _ r d a c b
  obtain ⟨e,s⟩ := h L (newOps r) U d a c b.1 b.2.1 b.2.2
  have o := incl_ord r d a c
  refine ⟨?_,⟨a,o,fun x y => e x y.val y.property⟩,fun t => (full o).mp (s t.2.1)⟩
  apply Set.ext
  exact fun x => ⟨fun v => ⟨x,v⟩,by rintro ⟨y,rfl⟩;exact b.2.2 y⟩

end Sub.S5463s1
