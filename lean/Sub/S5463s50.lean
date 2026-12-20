import Mathlib
import Audit.A5463
import Audit.A5463s50

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S5463s50

-- Revalidation of the structural proof in Sub.S8481 originally submitted by ysuny1172.
open Audit.A5463
open Set
abbrev U := ↥unitInterval

theorem fullImage (q : Bool → Unit → U) (z : q false ()=⊤) :
    Reduct (squareK prRes q {true} univ) ↔ q true ()=⊤ := by
  let A : Set Bool := {true}
  have form : Reduct (squareK prRes q A univ) ↔ XRedK prRes q A := by
    rw [reduct_iff,←xK_rec,←yK_iff]
    exact and_iff_left (rev_yredK_univ _ _)
  refine form.trans ⟨?_,?_⟩
  · intro h
    have v := (xK_iff prRes q A).mp h
    let l : Unit → U := fun _ => ⊤
    have e := (exCompK prRes q false z l).symm.trans (congrFun v l)
    apply top_unique
    rw [show (⊤ : U)=toK prRes (frows q A) (backK prRes (frows q A) l) () from congrFun e ()]
    apply iSup_le
    intro i
    have hi : i.val=true := i.property
    unfold frows
    rw [hi]
    apply (prRes.adj).mpr
    rw [show prRes.imp (q true ()) (q true ()) = ⊤ by
      apply top_unique
      exact (prRes.adj).mp (by rw [prRes.comm,prRes.unit])]
    exact le_top
  intro t
  apply (xK_iff prRes q A).mpr
  funext l
  exact (exCompK prRes q false z l).trans
    (exCompK prRes (frows q A) ⟨true,rfl⟩ t l).symm

noncomputable abbrev N := Audit.A5463s50.negP
theorem value (x : U) : (negL prRes x).val=N x.val := by
  change (exr_prImp x ⊥).val=_
  rw [exr_prImp_val,exr_unit_bot_eq_zero]
  by_cases e : x=0
  · subst x;simp [N,Audit.A5463s50.negP]
  have p : 0 < x := lt_of_le_of_ne x.property.1 (Ne.symm e)
  have u : x.val ≠ 0 := fun h => e (Subtype.ext h)
  simp [N,Audit.A5463s50.negP,u,not_le_of_gt p]

-- Both representations hold for exactly the same parameters on the
-- entire closed interval, including the endpoint where the rows agree.
theorem transfer (x : U) :
    Reduct (squareK prRes (negP prRes (exPair x)) {true} univ) ↔
    N x.val=N 0 ∧ ∀ u ∈ Set.Icc (0:ℝ) 1, ∀ v ∈ Set.Icc (0:ℝ) 1,
      ∃ z ∈ Set.Icc (0:ℝ) 1, max (u*N 0) (v*N x.val)=z*N x.val := by
  rw [fullImage _ (rev_neg_bot _)]
  have t : N 0=1 := by simp [N,Audit.A5463s50.negP]
  change negL prRes x=⊤ ↔ _
  rw [Subtype.ext_iff,value,exr_unit_top_eq_one,exr_one_val]
  constructor
  · intro h
    refine ⟨h.trans t.symm,fun u a v b => ⟨max u v,⟨a.1.trans (le_max_left _ _),max_le a.2 b.2⟩,?_⟩⟩
    simp only [h,t,mul_one]
  exact fun h => h.1.trans t

set_option maxHeartbeats 100000 in
theorem solution : Audit.A5463.claim_50 ↔ Audit.A5463s50.claim_1 := by
  constructor
  · intro h a p q
    exact (transfer ⟨a,p.le,q.le⟩).mp (h _ p q)
  intro h a p q
  exact (transfer a).mpr (h _ p q)

end Sub.S5463s50
