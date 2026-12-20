import Mathlib
import Audit.A4765
import Audit.A4765s10

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S4765s10

-- Revalidation of the structural proof in Sub.S8171 originally submitted by ysuny1172.
open Audit.A4765
open Audit.A4765s10 hiding induced
open Set
open scoped Classical

variable {X : Type} [CompleteLattice X] {g : X → X}

theorem equivalentTop : completeJ (⊤ : X) ↔ completeTop X :=
  ⟨fun j s h => j s h.symm,fun j s h => j s h.symm⟩

theorem sameMapping : fullF g ↔ mapping g := by
  constructor
  · rintro ⟨⟨core,_,frame⟩,top⟩
    refine ⟨top,core.1,core.2.1,core.2.2,?_⟩
    intro x fixed S ne mem
    have sub : S ⊆ Set.range g := fun y hy => (core.mem y).mpr (mem y hy)
    have r := frame x ((core.mem x).mpr fixed) S sub ne
    have fun_eq : inMeet g x = (fun y => g (x ⊓ y)) := funext (core.meet x)
    rwa [fun_eq] at r
  rintro ⟨top,l,i,keep,frame⟩
  have core : coreMap g := ⟨l,i,keep⟩
  refine ⟨⟨core,core.closed,?_⟩,top⟩
  intro x hx S sub ne
  have fun_eq : inMeet g x = (fun y => g (x ⊓ y)) := funext (core.meet x)
  rw [fun_eq]
  exact frame x ((core.mem x).mp hx) S ne (fun y hy => (core.mem y).mp (sub hy))

theorem sameNorm {T : Bin X} : leftT T ↔ leftNorm T := by
  unfold leftT tnorm leftC leftNorm keepsSup
  tauto

theorem sameSpike : (twoPoint : X → X) = spike := by
  funext x
  by_cases h : x = ⊤ <;> simp [twoPoint,spike,h]

theorem spikeFormula :
    Audit.A4765s10.induced (spike : X → X) = weakT := by
  funext x y
  by_cases l : x = ⊤ <;> by_cases r : y = ⊤ <;>
    simp [Audit.A4765s10.induced,weakT,spike,l,r]

theorem canonicalNorm (j : completeJ (⊤ : X)) :
    leftNorm (Audit.A4765s10.induced (spike : X → X)) := by
  rw [spikeFormula,← sameNorm]
  refine ⟨weak_tnorm X,?_⟩
  intro x S _
  by_cases h : x = ⊤
  · rw [show weakT x = id from funext fun y => by simp [weakT,h]]
    simp
  by_cases v : sSup S = ⊤
  · rw [v]
    refine le_antisymm (le_sSup (Set.mem_image_of_mem _ (j S v))) (sSup_le ?_)
    rintro _ ⟨y,_,rfl⟩
    exact (weak_tnorm X).2.1 x le_top
  have bot (y) (hy : y ∈ S) : weakT x y = ⊥ := by
    have ny : y ≠ ⊤ := fun hi => v (top_unique (hi ▸ le_sSup hy))
    simp [weakT,h,ny]
  have z : weakT x (sSup S) = ⊥ := by simp [weakT,h,v]
  rw [z]
  apply le_antisymm bot_le
  apply sSup_le
  rintro _ ⟨y,hy,rfl⟩
  exact (bot y hy).le

-- Associativity for the pointwise meet product forces the range
-- to be closed under ambient meets, not just its intrinsic meet.
def stable (g : X → X) := ∀ x y, g (g x ⊓ g y) = g x ⊓ g y

theorem stableOfAssoc (m : mapping g)
    (t : leftNorm (Audit.A4765s10.induced g)) : stable g := by
  have c := (sameMapping.mpr m).1.1
  intro x y
  by_cases hx : x = ⊤
  · rw [hx,m.1,top_inf_eq,c.2.1]
  by_cases hy : y = ⊤
  · rw [hy,m.1,inf_top_eq,c.2.1]
  have ny : g y ≠ ⊤ := fun h => hy (top_unique (h ▸ c.1 y))
  have nxy : g x ⊓ g y ≠ ⊤ := fun h =>
    ny (top_unique (le_trans h.ge inf_le_right))
  have z := t.2.2.2.1 x y y
  simp only [Audit.A4765s10.induced,hx,hy,or_self,ite_false,inf_idem,ny,nxy,c.2.1] at z
  have sub := (c.1 (g x ⊓ g y)).trans inf_le_right
  rw [inf_eq_left.mpr sub] at z
  exact z

theorem tieProducts (m : mapping g) (h : stable g) :
    unitize (Audit.A4765.induced g) = Audit.A4765s10.induced g := by
  have c := (sameMapping.mpr m).1.1
  funext x y
  by_cases hx : x = ⊤
  · simp [hx,unitize,Audit.A4765s10.induced]
  by_cases hy : y = ⊤
  · simp [hx,hy,unitize,Audit.A4765s10.induced]
  simp only [unitize,hx,hy,ite_false,Audit.A4765s10.induced,or_self]
  exact (c.meet _ _).trans (h x y)

-- This translation retains the very same witness in both directions.
theorem witnessCriterion (g : X → X) :
    (fullF g ∧ stable g ∧ leftT (unitize (Audit.A4765.induced g))) ↔
    (mapping g ∧ leftNorm (Audit.A4765s10.induced g)) := by
  rw [sameMapping,sameNorm]
  constructor
  · rintro ⟨m,s,t⟩
    rw [tieProducts m s] at t
    exact ⟨m,t⟩
  rintro ⟨m,t⟩
  have s := stableOfAssoc m t
  exact ⟨m,s,by rwa [tieProducts m s]⟩

theorem frameCriterion :
    (∀ x : X, keepsSup (fun y => x ⊓ y)) ↔ mapping (id : X → X) := by
  constructor
  · intro full
    refine ⟨rfl,fun x => le_rfl,fun x => rfl,?_,?_⟩
    · intro S _
      simp
    intro x _ S ne _
    exact full x S ne
  intro m x S ne
  exact m.2.2.2.2 x rfl S ne (fun _ _ => rfl)

theorem translateAt (X : Type) [CompleteLattice X] :
    (completeJ (⊤ : X) →
      fullF (twoPoint (X:=X)) ∧ ∃ f : X → X, fullF f ∧ leftT (unitize (Audit.A4765.induced f))) ↔
    (completeTop X → mapping (spike : X → X) ∧
      ∃ f : X → X, mapping f ∧ leftNorm (Audit.A4765s10.induced f)) := by
  rw [equivalentTop,sameSpike,sameMapping]
  constructor
  · intro old j
    have a := (old j).1
    obtain ⟨g,m,t⟩ := (old j).2
    by_cases s : stable g
    · exact ⟨a,g,(witnessCriterion g).mp ⟨m,s,t⟩⟩
    -- A nonclosed witness can be replaced by the two-valued map.
    exact ⟨a,spike,a,canonicalNorm (equivalentTop.mpr j)⟩
  intro alt j
  obtain ⟨a,g,w⟩ := alt j
  obtain ⟨m,_,t⟩ := (witnessCriterion g).mpr w
  exact ⟨a,g,m,t⟩

set_option maxHeartbeats 100000 in
theorem solution : Audit.A4765.claim_10 ↔ Audit.A4765s10.claim_1 := by
  constructor
  · intro orig X inst
    exact ⟨(translateAt X).mp (orig X),frameCriterion.mp⟩
  intro alt X inst
  exact (translateAt X).mpr (alt X).1

end Sub.S4765s10
