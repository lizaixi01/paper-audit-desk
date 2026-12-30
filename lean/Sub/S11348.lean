import Audit.A2581
import Audit.A2581s17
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
namespace Sub.S11348

open Audit.A2581 Audit.A2581s17

private def enc (l : Audit.A2581.Lit) : Audit.A2581s17.Lit :=
  if l.2 then .pos l.1 else .neg l.1

private def dec : Audit.A2581s17.Lit → Audit.A2581.Lit
  | .pos i => (i,true)
  | .neg i => (i,false)

private theorem ed (a : Audit.A2581s17.Lit) : enc (dec a) = a := by
  cases a <;> rfl

private theorem de (a : Audit.A2581.Lit) : dec (enc a) = a := by
  rcases a with ⟨i,_|_⟩ <;> rfl

private theorem encVar (a : Audit.A2581.Lit) : litVar (enc a) = a.1 := by
  rcases a with ⟨i,_|_⟩ <;> rfl

private theorem encNeg (a : Audit.A2581.Lit) : enc (Audit.A2581.neg a) = negLit (enc a) := by
  rcases a with ⟨i,_|_⟩ <;> rfl

private def ec (C : Cl) : CNFClause := (C.map enc).toFinset
private def ef (F : Form) : CNFFormula := F.map ec

private theorem fmSurj (G : CNFFormula) : ∃ F, ef F = G := by
  classical
  refine ⟨G.map (fun C => C.toList.map dec),?_⟩
  unfold ef
  rw [List.map_map]
  suffices t : (fun C : CNFClause => ec (C.toList.map dec)) = id by
    change List.map (fun C : CNFClause => ec (C.toList.map dec)) G = G
    rw [t,List.map_id]
  funext C
  change ((C.toList.map dec).map enc).toFinset = C
  have r : enc ∘ dec = id := funext ed
  rw [List.map_map,r,List.map_id,Finset.toList_toFinset]

private theorem efOccurs (F : Form) (l : Audit.A2581.Lit) :
    occurs F l ↔ literalInFormula (enc l) (ef F) := by
  constructor
  · rintro ⟨C,m,h⟩
    exact ⟨ec C,List.mem_map_of_mem m, List.mem_toFinset.mpr (List.mem_map_of_mem h)⟩
  · rintro ⟨D,k,h⟩
    obtain ⟨C,m,rfl⟩ := List.mem_map.mp k
    obtain ⟨a,p,q⟩ := List.mem_map.mp (List.mem_toFinset.mp h)
    have e : a = l := by simpa only [de] using congrArg dec q
    exact ⟨C,m,e ▸ p⟩

private theorem efFresh (F : Form) (i : ℕ) :
    fresh F i ↔ ¬ varOccursInFormula i (ef F) := by
  constructor
  · rintro h ⟨D,k,l,p,q⟩
    obtain ⟨C,m,rfl⟩ := List.mem_map.mp k
    obtain ⟨a,b,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp p)
    exact h C m a b ((encVar a).symm.trans q)
  · intro h C m a b ei
    exact h ⟨ec C,List.mem_map_of_mem m,enc a,List.mem_toFinset.mpr (List.mem_map_of_mem b),
      (encVar a).trans ei⟩

private theorem ofHit (s : Val) (l : Audit.A2581.Lit) (h : hits s l) :
    litValue (fun i => some (s i)) (enc l) = some true := by
  rcases l with ⟨i,_|_⟩ <;> simp [hits] at h <;> simp [enc,litValue,h]

private theorem toHit (s : ℕ → Option Bool) (l : Audit.A2581.Lit)
    (h : litValue s (enc l) = some true) : hits (fun i => (s i).getD false) l := by
  rcases l with ⟨i,_|_⟩ <;>
    rcases hs : s i with _|(_|_) <;> simp [hits,enc,litValue,hs] at h ⊢

private theorem efSat (F : Form) : sat F ↔ FormulaSatisfiable (ef F) := by
  constructor
  · rintro ⟨s,h⟩
    refine ⟨fun i => some (s i),?_⟩
    intro D k
    obtain ⟨C,m,rfl⟩ := List.mem_map.mp k
    obtain ⟨l,p,q⟩ := h C m
    exact ⟨enc l,List.mem_toFinset.mpr (List.mem_map_of_mem p),ofHit s l q⟩
  · rintro ⟨s,h⟩
    refine ⟨fun i => (s i).getD false,?_⟩
    intro C m
    obtain ⟨l,p,q⟩ := h (ec C) (List.mem_map_of_mem m)
    obtain ⟨a,b,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp p)
    exact ⟨a,b,toHit s a q⟩

private theorem extMem (F : Form) (i : ℕ) (a b : Audit.A2581.Lit) (D : CNFClause) :
    D ∈ ef (extF F i a b) ↔ D ∈ extendedFormula (ef F) i (enc a) (enc b) := by
  simp only [ef,extF,ext2,ext1,extendedFormula,List.map_cons,List.mem_cons,List.mem_append,
    List.not_mem_nil,or_false,ec,List.map_nil,List.toFinset_cons,List.toFinset_nil,encNeg]
  change D = {negLit (.pos i),enc b} ∨ D = {negLit (.pos i),enc a} ∨
    D = {Audit.A2581s17.Lit.pos i,negLit (enc a),negLit (enc b)} ∨ D ∈ ef F ↔
    D ∈ ef F ∨ D = {Audit.A2581s17.Lit.pos i,negLit (enc a),negLit (enc b)} ∨
      D = {negLit (.pos i),enc a} ∨ D = {negLit (.pos i),enc b}
  simp only [or_comm,or_assoc]

private theorem extSat (F : Form) (i : ℕ) (a b : Audit.A2581.Lit) :
    sat (extF F i a b) ↔ FormulaSatisfiable (extendedFormula (ef F) i (enc a) (enc b)) := by
  rw [efSat]
  unfold FormulaSatisfiable formulaSatisfiedBy
  simp only [extMem]

private theorem iffSat (P Q : CNFFormula) :
    SatisfiabilityEquivalent P Q ↔ (FormulaSatisfiable P ↔ FormulaSatisfiable Q) := by
  unfold SatisfiabilityEquivalent
  constructor
  · rintro (⟨p,q⟩|⟨p,q⟩)
    · exact ⟨fun _ => q,fun _ => p⟩
    · exact ⟨fun h => (p h).elim,fun h => (q h).elim⟩
  · intro e
    by_cases h : FormulaSatisfiable P
    · exact .inl ⟨h,e.mp h⟩
    · exact .inr ⟨h,fun k => h (e.mpr k)⟩

theorem solution : Audit.A2581.claim_17 ↔ Audit.A2581s17.claim_1 := by
  constructor
  · intro h G i l k
    obtain ⟨F,rfl⟩ := fmSurj G
    let a := dec l
    let b := dec k
    have el : enc a = l := ed l
    have ek : enc b = k := ed k
    rw [← el,← ek]
    intro hi ha hb
    apply (iffSat _ _).mpr
    exact (efSat F).symm.trans ((h F i a b ((efFresh F i).mpr hi)
      ((efOccurs F a).mpr ha) ((efOccurs F b).mpr hb)).trans (extSat F i a b))
  · intro h F i a b hi ha hb
    have e := h (ef F) i (enc a) (enc b) ((efFresh F i).mp hi)
      ((efOccurs F a).mp ha) ((efOccurs F b).mp hb)
    exact (efSat F).trans (((iffSat _ _).mp e).trans (extSat F i a b).symm)

end Sub.S11348
