import Mathlib
import Audit.A5313
import Audit.A5313s26

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S5313s26

-- Revalidation of the structural proof in Sub.S8441 originally submitted by ysuny1172.
open Audit.A5313
open Audit.A5313s26 (disjLaw generated laws)

theorem disjTransfer (d : Op) : DisjF d ↔ disjLaw d := by
  unfold DisjF Rise disjLaw
  tauto

theorem viaD (f : Op) : Induced f ↔ generated f := by
  constructor
  · rintro ⟨d,w,c,⟨l,r⟩,⟨p,q⟩,e⟩
    exact ⟨d,(disjTransfer d).mp w,c,fun x => ⟨l x,r x⟩,p,q,
      fun x y => congrFun (congrFun e x) y⟩
  rintro ⟨d,w,c,n,p,q,e⟩
  exact ⟨d,(disjTransfer d).mpr w,c,⟨fun x => (n x).1,fun x => (n x).2⟩,
    ⟨p,q⟩,funext fun x => funext (e x)⟩

theorem transferTest (f : Op) (Q : (U → U) → Prop) :
    SymTest f (fun N => NegF N ∧ Q N) ↔ laws f ∧ Q (NI f) := by
  constructor
  · rintro ⟨u,v,w,p⟩
    exact ⟨⟨u,v,w⟩,p⟩
  rintro ⟨⟨u,v,w⟩,p⟩
  exact ⟨u,v,w,p⟩

set_option maxHeartbeats 100000 in
theorem solution : Audit.A5313.claim_26 ↔ Audit.A5313s26.claim_1 := by
  apply forall_congr'
  intro f
  exact and_congr (iff_congr (viaD f) (transferTest f Continuous))
    (and_congr (iff_congr (viaD f) (transferTest f (fun N => StrictAnti N ∧ Continuous N)))
      (iff_congr (viaD f) (transferTest f Function.Involutive)))

end Sub.S5313s26
