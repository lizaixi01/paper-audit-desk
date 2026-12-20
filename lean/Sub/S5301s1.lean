import Mathlib
import Audit.A5301
import Audit.A5301s1

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S5301s1

-- Revalidation of the structural proof in Sub.S8421 originally submitted by ysuny1172.
open Audit.A5301
open Audit.A5301s1 (fuzzy rightVal)

theorem curves (f : U → U) : ICond f ↔ fuzzy f := by
  rw [cond_eq]
  exact ⟨fun e => ⟨e ▸ ranti f,fun t => (congrFun e t).symm⟩,
    fun h => funext fun t => (h.2 t).symm⟩

def wrap (f : U → U) (p : fuzzy f) : Fuz := ⟨f,(curves f).mpr p⟩
theorem readBack (f : Fuz) : fuzzy f.val := (curves f.val).mp f.property

abbrev Curves := {f : U → U // fuzzy f}
abbrev Classes := Quotient (inferInstance : Setoid Raw)
def asCurves : Fuz ≃ Curves where
  toFun f := ⟨f.val,readBack f⟩
  invFun f := wrap f.val f.property
  left_inv _ := rfl
  right_inv _ := rfl

-- Reindex the right-limit map along a proposed bijection. Its inverse
-- takes an endpoint-normalized representative and returns its index.
theorem reindexed (e : Curves ≃ Classes) :
    Function.Bijective (rawMap ∘ e) := by
  let back := fun f : Fuz => e.symm (Quotient.mk _ (represent f))
  have cancel (q : Classes) : (Quotient.mk _ (represent (rawMap q)) : Classes)=q := by
    induction q using Quotient.inductionOn with
    | _ a =>
      apply Quotient.sound
      have z : rr (represent (rawMap ⟦a⟧)).val=rr a.val := represented _
      refine Prod.ext ?_ z
      exact (recover_left (represent (rawMap ⟦a⟧)).property.1).symm.trans
        ((congrArg ll z).trans (recover_left a.property.1))
  have l : Function.LeftInverse back (rawMap ∘ e) := by
    intro x
    simp only [back,Function.comp_apply,cancel,e.symm_apply_apply]
  have r : Function.RightInverse back (rawMap ∘ e) := by
    intro f
    simp only [back,Function.comp_apply,e.apply_symm_apply]
    exact Subtype.ext (represented f)
  exact ⟨l.injective,r.surjective⟩

set_option maxHeartbeats 100000 in
theorem solution : Audit.A5301.claim_1 ↔ Audit.A5301s1.claim_1 := by
  constructor
  · intro h
    exact ⟨((Equiv.ofBijective rawMap h).trans asCurves).symm⟩
  rintro ⟨e⟩
  change Curves ≃ Classes at e
  have b := (reindexed e).comp e.symm.bijective
  unfold Audit.A5301.claim_1
  simpa only [Function.comp_assoc,Equiv.self_comp_symm,Function.comp_id] using b

end Sub.S5301s1
