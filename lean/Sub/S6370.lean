import Audit.A4234
import Audit.A4234s45

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S6370

private lemma empty_closure_free {G : Type} [Group G] :
    IsFreeGroup (Subgroup.closure (∅ : Set G)) := by
  have : Subsingleton (Subgroup.closure (∅ : Set G)) := by
    refine ⟨fun a b => Subtype.ext ?_⟩
    have ha : a.1 = 1 := by simpa [Subgroup.closure_empty] using a.2
    have hb : b.1 = 1 := by simpa [Subgroup.closure_empty] using b.2
    exact ha.trans hb.symm
  let f : FreeGroup Empty →* Subgroup.closure (∅ : Set G) := 1
  have hf : Function.Bijective f :=
    ⟨fun _ _ _ => Subsingleton.elim _ _, fun g => ⟨1, Subsingleton.elim _ g⟩⟩
  exact IsFreeGroup.ofMulEquiv (MulEquiv.ofBijective f hf)

theorem solution : Audit.A4234.claim_45 ↔ Audit.A4234s45.claim_1 := by
  constructor
  · intro h A hA
    obtain ⟨C, hC, hbound⟩ := h (A : Set (Matrix.SpecialLinearGroup (Fin 2) ℤ)) hA
    refine ⟨C, hC, fun p hp hAbar g => ?_⟩
    have heq : Audit.A4234s45.reduceMod p = Audit.A4234.helfReduction p := rfl
    rw [heq] at hAbar
    obtain ⟨w, hw, hprod, hlen⟩ := hbound p hp hAbar g
    rw [← heq] at hw
    exact ⟨w, hw, hlen, hprod⟩
  · intro h A _
    have h0 : IsFreeGroup
        (Subgroup.closure ((∅ : Finset (Matrix.SpecialLinearGroup (Fin 2) ℤ)) :
          Set (Matrix.SpecialLinearGroup (Fin 2) ℤ))) := by
      rw [Finset.coe_empty]
      exact empty_closure_free
    obtain ⟨C, hC, hbound⟩ := h ∅ h0
    refine ⟨C, hC, fun p hp _ g => ?_⟩
    have h0p : IsFreeGroup
        (Subgroup.closure
          (Audit.A4234s45.reduceMod p ''
            ((∅ : Finset (Matrix.SpecialLinearGroup (Fin 2) ℤ)) :
              Set (Matrix.SpecialLinearGroup (Fin 2) ℤ)))) := by
      rw [Finset.coe_empty, Set.image_empty]
      exact empty_closure_free
    obtain ⟨w, hw, hlen, hprod⟩ := hbound p hp h0p g
    have hsub :
        Audit.A4234s45.reduceMod p ''
            ((∅ : Finset (Matrix.SpecialLinearGroup (Fin 2) ℤ)) :
              Set (Matrix.SpecialLinearGroup (Fin 2) ℤ)) ⊆
          Audit.A4234.helfReduction p '' A := by
      simp
    exact ⟨w, fun x hx => (hw x hx).imp (fun hx' => hsub hx') (fun hx' => hsub hx'), hprod, hlen⟩

end Sub.S6370
