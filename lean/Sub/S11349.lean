import Audit.A2581
import Audit.A2581s16
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Function
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Nat.Basic
import Mathlib.Data.List.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FinCases

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S11349

open Audit.A2581 Audit.A2581s16

private theorem parentPair (h : Audit.A2581.claim_16)
    (p : Audit.A2581.Lit) (A B : Cl) (s : Val)
    (ha : holds s (p :: A)) (hb : holds s (Audit.A2581.neg p :: B)) :
    holds s (A ++ B) := by
  apply h [p :: A,Audit.A2581.neg p :: B] A B p (by simp) (by simp) s
  intro C m
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl | rfl
  · exact ha
  · exact hb

private def marked {V : Type} (t : Audit.A2581s16.Lit V → Option Bool)
    (l : Audit.A2581s16.Lit V) : Audit.A2581.Lit := (1,decide (t l = some true))

private def encodeTail {V : Type} {n : ℕ} (t : Audit.A2581s16.Lit V → Option Bool)
    (a : Fin n → Audit.A2581s16.Lit V) : Cl := List.ofFn (fun i => marked t (a i))

private theorem tailIff {V : Type} {n : ℕ} (t : Audit.A2581s16.Lit V → Option Bool)
    (a : Fin n → Audit.A2581s16.Lit V) (s : Val) (hs : s 1 = true) :
    holds s (encodeTail t a) ↔ satsClause t (Set.range a) := by
  constructor
  · rintro ⟨l,h,q⟩
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp h
    exact ⟨a i,⟨i,rfl⟩,by simpa [hits,marked,hs,eq_comm] using q⟩
  · rintro ⟨_,⟨i,rfl⟩,q⟩
    exact ⟨marked t (a i),List.mem_ofFn.mpr ⟨i,rfl⟩,by simp [hits,marked,hs,q]⟩

private theorem forwardRes (h : Audit.A2581.claim_16) : Audit.A2581s16.claim_1 := by
  intro V x n m a b F ha hb t ht hm D hd
  rw [Finset.mem_singleton] at hd
  subst D
  let p : Audit.A2581.Lit := (0,true)
  let s : Val := fun i => if i = 0 then decide (t (.pos x) = some true) else true
  have hs : s 1 = true := rfl
  have left : holds s (p :: encodeTail t a) := by
    obtain ⟨l,k,q⟩ := hm _ ha
    rcases Set.mem_insert_iff.mp k with rfl|k
    · exact ⟨p,List.mem_cons_self,by simp [hits,p,s,q]⟩
    · obtain ⟨w,r,u⟩ := (tailIff t a s hs).mpr ⟨l,k,q⟩
      exact ⟨w,List.mem_cons_of_mem p r,u⟩
  have right : holds s (Audit.A2581.neg p :: encodeTail t b) := by
    obtain ⟨l,k,q⟩ := hm _ hb
    rcases Set.mem_insert_iff.mp k with rfl|k
    · have hp : t (.pos x) = some false := (ht x false).mpr q
      exact ⟨Audit.A2581.neg p,List.mem_cons_self,by simp [hits,Audit.A2581.neg,p,s,hp]⟩
    · obtain ⟨w,r,u⟩ := (tailIff t b s hs).mpr ⟨l,k,q⟩
      exact ⟨w,List.mem_cons_of_mem _ r,u⟩
  obtain ⟨w,k,q⟩ := parentPair h p _ _ s left right
  rcases List.mem_append.mp k with k|k
  · obtain ⟨l,k,e⟩ := (tailIff t a s hs).mp ⟨w,k,q⟩
    exact ⟨l,Or.inl k,e⟩
  · obtain ⟨l,k,e⟩ := (tailIff t b s hs).mp ⟨w,k,q⟩
    exact ⟨l,Or.inr k,e⟩

private def litMap (l : Audit.A2581.Lit) : Audit.A2581s16.Lit ℕ :=
  if l.2 then .pos l.1 else .neg l.1

private def evalLit (s : Val) : Audit.A2581s16.Lit ℕ → Option Bool
  | .pos i => some (s i)
  | .neg i => some (!s i)

private theorem consistentEval (s : Val) : consistentAssign (evalLit s) := by
  intro i c
  simp [evalLit]

private theorem litMapIff (s : Val) (l : Audit.A2581.Lit) :
    evalLit s (litMap l) = some true ↔ hits s l := by
  rcases l with ⟨i,_|_⟩ <;> simp [evalLit,litMap,hits]

private def enumCl (A : Cl) (j : Fin A.length) := litMap (A.get j)

private theorem upParent (s : Val) (l : Audit.A2581.Lit) (A : Cl) (h : holds s (l :: A)) :
    satsClause (evalLit s) (insert (litMap l) (Set.range (enumCl A))) := by
  obtain ⟨v,k,q⟩ := h
  refine ⟨litMap v,?_,(litMapIff s v).mpr q⟩
  rcases List.mem_cons.mp k with rfl|k
  · exact Set.mem_insert _ _
  · obtain ⟨j,rfl⟩ := List.mem_iff_get.mp k
    exact Set.mem_insert_of_mem _ ⟨j,rfl⟩

private theorem downRes (h : Audit.A2581s16.claim_1)
    (s : Val) (i : ℕ) (A B : Cl) (u : holds s ((i,true) :: A)) (v : holds s ((i,false) :: B)) :
    holds s (A ++ B) := by
  classical
  let P := insert (Audit.A2581s16.Lit.pos i) (Set.range (enumCl A))
  let Q := insert (Audit.A2581s16.Lit.neg i) (Set.range (enumCl B))
  let F : Finset (Set (Audit.A2581s16.Lit ℕ)) := {P,Q}
  have hf : satsFormula (evalLit s) F := by
    intro C m
    rcases Finset.mem_insert.mp m with rfl|m
    · exact upParent s (i,true) A u
    · rw [Finset.mem_singleton] at m
      rw [m]
      exact upParent s (i,false) B v
  have e := h ℕ i A.length B.length (enumCl A) (enumCl B) F
    (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    (evalLit s) (consistentEval s) hf _ (Finset.mem_singleton_self _)
  obtain ⟨w,k,q⟩ := e
  rcases k with ⟨j,rfl⟩|⟨j,rfl⟩
  · exact ⟨A.get j,List.mem_append.mpr (.inl (List.get_mem _ _)),(litMapIff s _).mp q⟩
  · exact ⟨B.get j,List.mem_append.mpr (.inr (List.get_mem _ _)),(litMapIff s _).mp q⟩

theorem solution : Audit.A2581.claim_16 ↔ Audit.A2581s16.claim_1 := by
  refine ⟨forwardRes,?_⟩
  rintro h F A B ⟨i,_|_⟩ ha hb s hm
  · obtain ⟨l,k,q⟩ := downRes h s i B A (hm _ hb) (hm _ ha)
    exact ⟨l,List.mem_append.mpr (List.mem_append.mp k).symm,q⟩
  · exact downRes h s i A B (hm _ ha) (hm _ hb)

end Sub.S11349
