import Audit.A3070
import Audit.A3070s5

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3070s5

open scoped Pointwise

theorem coset_eq {G : Type} [CommGroup G] (K : Subgroup G) (x : G) :
    x • (K : Set G) = Audit.A3070s5.cosetK K x := by
  ext y
  rw [Set.mem_smul_set]
  constructor
  · rintro ⟨z,hz,rfl⟩
    exact ⟨⟨z,hz⟩,rfl⟩
  · rintro ⟨z,rfl⟩
    exact ⟨z.val,z.property,rfl⟩

theorem delta_eq {G : Type} [CommGroup G] (H K : Subgroup G) :
    Audit.A3070s5.deltaSub H K = Audit.A3070.groupDelta H K := by
  unfold Audit.A3070s5.deltaSub
  apply Subgroup.closure_eq_of_le
  · intro p hp
    change (p.1 : G) = (p.2 : G)⁻¹ at hp
    change (p.1 : G) ∈ K ∧ (p.2 : G) = (p.1 : G)⁻¹
    constructor
    · rw [hp]
      exact K.inv_mem p.2.property
    · rw [hp,inv_inv]
  · intro p hp
    apply Subgroup.subset_closure
    change (p.1 : G) ∈ K ∧ (p.2 : G) = (p.1 : G)⁻¹ at hp
    change (p.1 : G) = (p.2 : G)⁻¹
    rw [hp.2,inv_inv]

set_option maxHeartbeats 100000 in
theorem solution : Audit.A3070.claim_5 ↔ Audit.A3070s5.claim_1 := by
  unfold Audit.A3070.claim_5 Audit.A3070s5.claim_1
  unfold Audit.A3070s5.cosetHK Audit.A3070s5.hkSub
  constructor
  · intro h G _ _
    letI := Fintype.ofFinite G
    intro H K
    obtain ⟨⟨h1,h2,h3⟩,h4,h5⟩ := h G H K
    refine ⟨?_,h2,h3,?_,h5⟩
    · intro x y
      change (Audit.A3070s5.cosetK K (x:G) = Audit.A3070s5.cosetK K (y:G)) ↔
        (Audit.A3070s5.cosetK (H ⊓ K) (x:G) = Audit.A3070s5.cosetK (H ⊓ K) (y:G))
      rw [← coset_eq K (x:G),← coset_eq K (y:G),← coset_eq (H ⊓ K) (x:G),
        ← coset_eq (H ⊓ K) (y:G)]
      exact h1 x y
    · obtain ⟨e⟩ := h4
      exact ⟨(QuotientGroup.quotientMulEquivOfEq (delta_eq H K)).trans e⟩
  · intro h G _ _ H K
    obtain ⟨h1,h2,h3,h4,h5⟩ := h G H K
    refine ⟨⟨?_,h2,h3⟩,?_,h5⟩
    · intro x y
      rw [coset_eq K (x:G),coset_eq K (y:G),coset_eq (H ⊓ K) (x:G),
        coset_eq (H ⊓ K) (y:G)]
      exact h1 x y
    · obtain ⟨e⟩ := h4
      exact ⟨(QuotientGroup.quotientMulEquivOfEq (delta_eq H K).symm).trans e⟩

end Sub.S3070s5
