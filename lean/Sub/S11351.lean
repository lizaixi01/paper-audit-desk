import Audit.A2581
import Audit.A2581s5
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Image
import Mathlib.Data.Nat.Basic
import Mathlib.Data.List.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FinCases

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S11351

open Audit.A2581 Audit.A2581s5

private abbrev Signed := Audit.A2581s5.Lit
private abbrev Table := List (Finset Signed)

private def trail : List Signed → Table → Bool
  | [],F => decide ((∅ : Finset Signed) ∈ F)
  | l :: ls,F => decide (({l} : Finset Signed) ∈ F) && trail ls (unitSimplify F l)

private theorem runTrail {ls : List Signed} {F : Table} (k : trail ls F = true) :
    UpConflict F := by
  induction ls generalizing F with
  | nil =>
    exact .emptyMem (of_decide_eq_true k)
  | cons l ls ih =>
    have u := Bool.and_eq_true_iff.mp k
    exact .step (l := l) (of_decide_eq_true u.1) (ih u.2)

private def ratTrace (F : Table) (x : Signed) (lines : List (List Signed)) : Bool :=
  F.all (fun D => if complLit x ∈ D then
     lines.any (fun tr => trail tr (F ++ negUnits (({x} : Finset Signed) ∪ D.erase (complLit x))))
   else true)

private theorem ratSound (F : Table) (x : Signed) (lines : List (List Signed))
    (k : ratTrace F x lines = true) : IsRAT F {x} x := by
  refine ⟨Finset.mem_singleton_self _,?_⟩
  intro D hd h
  have ok := List.all_eq_true.mp k D hd
  simp only [h,ite_true] at ok
  obtain ⟨tr,_,r⟩ := List.any_eq_true.mp ok
  exact runTrail r

private def firstTraces := [[pa,nb,pd,pc],[pa,nc,nb,nd],[pa,pb,pc,pd]]
private def secondTraces := [[na],[na,nb,nc],[na,nb,nc,nd]]

private theorem checkRat : testUnit figOne (-1) =
    (ratTrace exampleFormula na firstTraces && ratTrace figureFormula na firstTraces) := by decide

private theorem checkNext : testUnit (([-1] :: figOne).erase [-1,2,4]) 2 =
    ratTrace afterDeletion pb secondTraces := by decide

private theorem finish : up 5 ([2] :: (([-1] :: figOne).erase [-1,2,4])) =
    trail [na,pb,nd,nc] afterSecond := by decide

private theorem firstCase : up 5 (figOne ++ [[1],[-2],[3]]) =
    trail [pa,nb,pd,pc] (exampleFormula ++ [{pa},{nb},{pc}]) := by decide
private theorem secondCase : up 5 (figOne ++ [[1],[-3],[-4]]) =
    trail [pa,nc,nb,nd] (exampleFormula ++ [{pa},{nc},{nd}]) := by decide
private theorem thirdCase : up 5 (figOne ++ [[1],[2],[4]]) =
    trail [pa,pb,pc,pd] (exampleFormula ++ [{pa},{pb},{pd}]) := by decide

private theorem decodeRemoved :
    ([-1,2,4] ∈ ([-1] :: figOne)) ↔ ({na,pb,pd} : Finset Signed) ∈ afterFirst := by decide

private theorem firstToSecond (h : Audit.A2581.claim_5) : Audit.A2581s5.claim_1 := by
  obtain ⟨u,v,w,t,k,q,z,_⟩ := h
  have both := Bool.and_eq_true_iff.mp (checkRat.symm.trans t)
  have hr := ratSound exampleFormula na firstTraces both.1
  have hrf := ratSound figureFormula na firstTraces both.2
  have hr2 := ratSound afterDeletion pb secondTraces (checkNext.symm.trans q)
  have hf : UpConflict afterSecond := runTrail (finish.symm.trans z)
  refine ⟨rfl,rfl,?_,rfl,rfl,by decide,
    rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,
    by decide,by decide,by decide,by decide,
    by decide,by decide,by decide,hr,?_,
    runTrail (firstCase.symm.trans u),runTrail (secondCase.symm.trans v),
    runTrail (thirdCase.symm.trans w),hrf,rfl,decodeRemoved.mp k,rfl,hr2,rfl,?_,hf,rfl,?_⟩
  · unfold exampleFormula figureFormula
    apply List.Perm.cons
    apply List.Perm.cons
    apply List.Perm.cons
    apply List.Perm.cons
    exact List.Perm.swap _ _ _
  · exact fun D hd hd' => hr.2 D hd hd'
  · have hem : negUnits ∅ = [] := by decide
    unfold IsAsymTaut
    rw [hem,List.append_nil]
    exact hf
  · exact List.mem_append.mpr (.inr List.mem_cons_self)

private theorem recover (h : Audit.A2581s5.claim_1) : Audit.A2581.claim_5 := by
  have gone : ({na,pb,pd} : Finset Signed) ∈ afterFirst :=
    h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  refine ⟨firstCase.trans (by decide),secondCase.trans (by decide),
    thirdCase.trans (by decide),checkRat.trans (by decide),decodeRemoved.mpr gone,
    checkNext.trans (by decide),finish.trans (by decide),?_⟩
  intro a b c d
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem solution : Audit.A2581.claim_5 ↔ Audit.A2581s5.claim_1 :=
  ⟨firstToSecond,recover⟩

end Sub.S11351
