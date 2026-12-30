import Audit.A2581
import Audit.A2581s15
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
namespace Sub.S11350

open Audit.A2581 Audit.A2581s15

private def Laws : Prop := ∀ P Q : Prop,
    ((¬ P ∨ (P ∧ Q)) ↔ (Q ∨ (¬ Q ∧ ¬ P))) ∧
    (((P ∧ Q) ∨ (¬ P ∧ ¬ Q)) ↔ ((¬ P ∨ (P ∧ Q)) ∧ (P ∨ (¬ P ∧ ¬ Q)))) ∧
    ((P → Q) → (¬ P ∨ (P ∧ Q)))

private theorem fromList (h : Audit.A2581.claim_15) : Laws := by
  classical
  let code := fun p : Prop => if p then ([] : Form) else [[]]
  have model (p : Prop) (s : Val) : models s (code p) ↔ p := by
    by_cases hp : p
    · simp [code,hp,models]
    · simp [code,hp,models,holds]
  have e (p : Prop) : sat (code p) = p := propext
    ⟨fun ⟨s,m⟩ => (model p s).mp m,fun k => ⟨fun _ => false,(model p _).mpr k⟩⟩
  intro P Q
  obtain ⟨_,step,dual,both,_⟩ := h
  refine ⟨?_,?_,?_⟩
  · simpa only [satPreserving,unsatPreserving,e] using dual (code P) (code Q)
  · simpa only [satEquivalent,satPreserving,unsatPreserving,e] using both (code P) (code Q)
  · intro imp
    have k := step (code P) (code Q) (fun s m => (model Q s).mpr (imp ((model P s).mp m)))
    simpa only [satPreserving,e] using k

private theorem fromSet (h : Audit.A2581s15.claim_1) : Laws := by
  classical
  let code := fun p : Prop => if p then (∅ : Formula ℕ) else {∅}
  have model (p : Prop) (s : Finset (Audit.A2581s15.Lit ℕ)) (a : Audit.A2581s15.Lit ℕ → Bool) :
      SatFormula s a (code p) ↔ p := by
    by_cases hp : p
    · simp [code,hp,SatFormula]
    · simp [code,hp,SatFormula,SatClause]
  have e (p : Prop) : SatisfiableF (code p) = p := by
    apply propext
    constructor
    · rintro ⟨s,a,_,m⟩
      exact (model p s a).mp m
    · intro k
      exact ⟨∅,fun _ => false,by simp [Consist],(model p _ _).mpr k⟩
  intro P Q
  obtain ⟨_,_,_,_,_,both,step,dual,_⟩ := h ℕ (code P) (code Q) ∅
  refine ⟨?_,?_,?_⟩
  · simpa only [SatPres,UnsatPres,e] using dual
  · simpa only [SatEquiv,SatPres,UnsatPres,e] using both
  · intro imp
    have k := step (fun s a _ m => (model Q s a).mpr (imp ((model P s a).mp m)))
    simpa only [SatPres,e] using k

private theorem listResult (h : Laws) : Audit.A2581.claim_15 := by
  have drop (F : Form) (C : Cl) : satPreserving (C :: F) F := by
    apply (h (sat (C :: F)) (sat F)).2.2
    rintro ⟨s,m⟩
    exact ⟨s,fun A p => m A (List.mem_cons_of_mem _ p)⟩
  refine ⟨?_,?_,fun F G => (h (sat F) (sat G)).1,
    fun F G => (h (sat F) (sat G)).2.1,?_,drop⟩
  · rintro F p ⟨s,m⟩
    obtain ⟨l,k,_⟩ := m [] p
    exact List.not_mem_nil k
  · intro F G imp
    apply (h (sat F) (sat G)).2.2
    rintro ⟨s,m⟩
    exact ⟨s,imp s m⟩
  · intro F C
    exact (h (sat (C :: F)) (sat F)).1.mp (drop F C)

private theorem setResult (h : Laws) : Audit.A2581s15.claim_1 := by
  intro V inst F G C
  have step (X Y : Formula V) (imp : LogImplies X Y) : SatPres X Y := by
    apply (h (SatisfiableF X) (SatisfiableF Y)).2.2
    rintro ⟨s,a,k,m⟩
    exact ⟨s,a,k,imp s a k m⟩
  have t := h (SatisfiableF F) (SatisfiableF G)
  refine ⟨?_,Iff.rfl,Iff.rfl,Iff.rfl,Iff.rfl,t.2.1,step F G,t.1,?_,?_⟩
  · rintro p ⟨s,a,_,m⟩
    obtain ⟨l,k,_⟩ := m ∅ p
    exact Finset.notMem_empty l k
  · apply (h (SatisfiableF (insert C F)) (SatisfiableF F)).1.mp
    exact step (insert C F) F (fun _ _ _ m D k => m D (Finset.mem_insert_of_mem k))
  · exact step F (F.erase C) (fun _ _ _ m D k => m D (Finset.mem_of_mem_erase k))

theorem solution : Audit.A2581.claim_15 ↔ Audit.A2581s15.claim_1 :=
  ⟨fun h => setResult (fromList h),fun h => listResult (fromSet h)⟩

end Sub.S11350
