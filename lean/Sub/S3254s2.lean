import Mathlib
import Audit.A3254
import Audit.A3254s2

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3254s2

set_option maxHeartbeats 100000 in
theorem image_count {α Z : Type} (X : Finset α) (Y : Finset Z) (f : α → Z) :
    Set.ncard {p : X × Z | p.2 ∈ (↑Y : Set Z) ∧ f p.1 = p.2} =
      Set.ncard {p : α × Z | p.1 ∈ X ∧ p.2 ∈ Y ∧ f p.1 = p.2} := by
  rw [Set.ncard_ofPred, Set.ncard_ofPred]
  apply Nat.card_congr
  exact {
    toFun := fun p => ⟨(p.1.1.1,p.1.2),p.1.1.2,p.2.1,p.2.2⟩
    invFun := fun p => ⟨(⟨p.1.1,p.2.1⟩,p.1.2),p.2.2.1,p.2.2.2⟩
    left_inv := fun p => by cases p; rfl
    right_inv := fun p => by cases p; rfl }

set_option maxHeartbeats 100000 in
theorem collision_count {α Z : Type} (X : Finset α) (f : α → Z) :
    Set.ncard {p : X × X | f p.1 = f p.2} =
      Set.ncard {p : α × α | p.1 ∈ X ∧ p.2 ∈ X ∧ f p.1 = f p.2} := by
  rw [Set.ncard_ofPred, Set.ncard_ofPred]
  apply Nat.card_congr
  exact {
    toFun := fun p => ⟨(p.1.1.1,p.1.2.1),p.1.1.2,p.1.2.2,p.2⟩
    invFun := fun p => ⟨(⟨p.1.1,p.2.1⟩,⟨p.1.2,p.2.2.1⟩),p.2.2.2⟩
    left_inv := fun p => by cases p; rfl
    right_inv := fun p => by cases p; rfl }

set_option maxHeartbeats 100000 in
theorem solution : Audit.A3254.claim_2 ↔ Audit.A3254s2.claim_1 := by
  unfold Audit.A3254.claim_2 Audit.A3254s2.claim_1
  constructor
  · intro h X Z Y f hX hY
    letI := Fintype.ofFinite X
    have hresult := h X Z Finset.univ hY.toFinset f
    simpa only [Finset.mem_univ,true_and,Set.Finite.mem_toFinset,← Set.ncard_eq_toFinset_card Y hY] using hresult
  · intro h α Z X Y f
    have hresult := h (↥X) Z (↑Y : Set Z) (fun i => f i) (inferInstance : Finite ↥X) Y.finite_toSet
    rw [Set.ncard_coe_finset,image_count X Y f,collision_count X f] at hresult
    exact hresult

end Sub.S3254s2
