import Mathlib
import Audit.A5463
import Audit.A5463s26

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S5463s26

-- Revalidation of the structural proof in Sub.S8462 originally submitted by ysuny1172.
open Audit.A5463
open Audit.A5463s26 (objects)

variable {X Y : Type} (R : X → Y → Prop) (K : Set Y)

theorem removeFamily :
    YRedF crispRes R K ↔ ∀ A : Set Y, ∃ B : Set Y, B ⊆ K ∧ objects R A = objects R B := by
  constructor
  · intro h A
    obtain ⟨u,t⟩ := h (fun i => i ∈ A)
    have w := (cr_backF_eq_iff R K _ _).mp t
    refine ⟨Subtype.val '' {i : K | u i},?_,?_⟩
    · rintro _ ⟨i,_,rfl⟩
      exact i.property
    apply Set.ext
    intro j
    refine (w j).trans ⟨?_,?_⟩
    · rintro g _ ⟨i,m,rfl⟩
      exact g i m
    exact fun g i m => g _ ⟨i,m,rfl⟩
  intro h u
  obtain ⟨B,m,w⟩ := h {i | u i}
  refine ⟨fun i => i.val ∈ B,(cr_backF_eq_iff R K _ _).mpr ?_⟩
  intro j
  refine (Set.ext_iff.mp w j).trans ⟨?_,?_⟩
  · exact fun q i g => q _ g
  exact fun q i g => q ⟨i,m g⟩ g

theorem removeSingle (x : Y) : cr_gen (fun y x => R x y) x {z | z ≠ x} ↔
    ∃ U, x ∉ U ∧ objects R {x}=objects R U := by
  unfold cr_gen
  apply exists_congr
  intro U
  constructor
  · rintro ⟨p,t⟩
    exact ⟨fun h => p h rfl,Set.ext fun j => by simpa [objects] using t j⟩
  rintro ⟨p,t⟩
  refine ⟨?_,fun j => ?_⟩
  · exact fun z h e => p (e ▸ h)
  simpa [objects] using Set.ext_iff.mp t j

set_option maxHeartbeats 100000 in
theorem solution : Audit.A5463.claim_26 ↔ Audit.A5463s26.claim_1 := by
  have point {A B : Type} (r : A → B → Prop) (k : Set B) :
      (YRedF crispRes r k ↔ ∀ x ∉ k, cr_gen (fun y x => r x y) x {z | z ≠ x}) ↔
      ((∀ U, ∃ V, V ⊆ k ∧ objects r U=objects r V) ↔ ∀ x ∉ k, ∃ U, x ∉ U ∧ objects r {x}=objects r U) :=
    iff_congr (removeFamily r k) (forall_congr' fun x => imp_congr_right fun _ => removeSingle r x)
  exact ⟨fun h A B r k => (point r k).mp (h r k),fun h {_ _} r k => (point r k).mpr (h _ _ r k)⟩

end Sub.S5463s26
