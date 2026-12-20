import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3555s16

open scoped Classical
abbrev Plane := Fin 2 → ℝ
def cross (a b : Plane) : ℝ := a 0*b 1-a 1*b 0
noncomputable def direction (t : ℝ) : Plane := fun i => if i=0 then Real.cos t else Real.sin t
noncomputable def boundary (a : Fin 3 → ℝ) (i : Fin 6) : Plane :=
  match i.val with
  | 0 => direction (a 0)
  | 1 => direction (a 1)
  | 2 => direction (a 2)
  | 3 => -direction (a 0)
  | 4 => -direction (a 1)
  | _ => -direction (a 2)
def sector (p : Plane) (a : Fin 3 → ℝ) (i : Fin 6) : Set Plane :=
  {x | 0<cross (boundary a i) (x-p) ∧ 0<cross (x-p) (boundary a (i+1))}
def claim_1 : Prop :=
  ∀ P : Finset Plane,6 ∣ P.card →
    ∃ (p : Plane) (a : Fin 3 → ℝ),0≤a 0 ∧ a 0<a 1 ∧ a 1<a 2 ∧ a 2<Real.pi ∧
      ∃ S : Fin 6 → Finset Plane,
        (∀ i,S i⊆P) ∧ (∀ i,(S i).card=P.card/6) ∧ Pairwise (Function.onFun Disjoint S) ∧
        (∀ i,∀ x∈S i,x∈closure (sector p a i))

end Audit.A3555s16
