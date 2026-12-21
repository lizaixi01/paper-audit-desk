import Mathlib
import Audit.A3307
import Audit.A3307s35

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3307s35

theorem solution : Audit.A3307.claim_35 ↔ Audit.A3307s35.claim_1 := by
  constructor
  · intro h G _ _ _ _ a ha
    have hmul_cl : ∀ {S : Set G} {x y : G},
        x ∈ closure S → y ∈ closure ({1} : Set G) → x * y ∈ closure S := by
      intro S x y hx hy
      have hpre : IsClosed ((fun z : G => x * z) ⁻¹' closure S) :=
        isClosed_closure.preimage (continuous_const.mul continuous_id)
      have hsub : ({1} : Set G) ⊆ (fun z : G => x * z) ⁻¹' closure S :=
        Set.singleton_subset_iff.mpr (show x * 1 ∈ closure S by rw [mul_one]; exact hx)
      exact closure_minimal hsub hpre hy
    let N : Subgroup G :=
      { carrier := closure ({1} : Set G)
        one_mem' := subset_closure rfl
        mul_mem' := fun hx hy => hmul_cl hx hy
        inv_mem' := by
          intro x hx
          have hpre : IsClosed ((fun z : G => z⁻¹) ⁻¹' closure ({1} : Set G)) :=
            isClosed_closure.preimage continuous_inv
          have hsub : ({1} : Set G) ⊆ (fun z : G => z⁻¹) ⁻¹' closure ({1} : Set G) :=
            Set.singleton_subset_iff.mpr
              (show (1 : G)⁻¹ ∈ closure ({1} : Set G) by rw [inv_one]; exact subset_closure rfl)
          exact closure_minimal hsub hpre hx }
    haveI : N.Normal := ⟨fun n hn g => by
      rw [mul_comm g n, mul_assoc, mul_inv_cancel, mul_one]
      exact hn⟩
    let q : G → G ⧸ N := Quotient.mk (QuotientGroup.leftRel N)
    have hq_cont : Continuous q := continuous_coinduced_rng
    have hcl1 : IsClosed ({1} : Set (G ⧸ N)) := by
      apply isClosed_coinduced.mpr
      have h1 : q ⁻¹' ({1} : Set (G ⧸ N)) = closure ({1} : Set G) := by
        ext x
        exact QuotientGroup.eq_one_iff x
      change IsClosed (q ⁻¹' ({1} : Set (G ⧸ N)))
      rw [h1]
      exact isClosed_closure
    haveI : T2Space (G ⧸ N) := ⟨fun x y hxy => by
      have hopen : IsOpen (((fun p : (G ⧸ N) × (G ⧸ N) => p.1⁻¹ * p.2) ⁻¹' ({1} : Set (G ⧸ N)))ᶜ) :=
        (hcl1.preimage (continuous_fst.inv.mul continuous_snd)).isOpen_compl
      have hmem : (x, y) ∈ ((fun p : (G ⧸ N) × (G ⧸ N) => p.1⁻¹ * p.2) ⁻¹' ({1} : Set (G ⧸ N)))ᶜ := by
        intro h1
        change x⁻¹ * y = 1 at h1
        exact hxy (by rw [← mul_inv_cancel_left x y, h1, mul_one])
      rcases isOpen_prod_iff.mp hopen x y hmem with ⟨u, v, hu, hv, hxu, hyv, huv⟩
      exact ⟨u, v, hu, hv, hxu, hyv, Set.disjoint_left.mpr fun z hzu hzv =>
        huv (Set.mk_mem_prod hzu hzv) (inv_mul_cancel z)⟩⟩
    have hsat : q ⁻¹' (q '' closure (Set.range a)) = closure (Set.range a) := by
      apply Set.Subset.antisymm
      · intro x hx
        rcases hx with ⟨y, hy, hyx⟩
        have hmem : y⁻¹ * x ∈ closure ({1} : Set G) := QuotientGroup.eq.mp hyx
        have hprod : y * (y⁻¹ * x) ∈ closure (Set.range a) := hmul_cl hy hmem
        rw [mul_inv_cancel_left] at hprod
        exact hprod
      · intro x hx
        exact ⟨x, hx, rfl⟩
    have hcl_im : IsClosed (q '' closure (Set.range a)) := by
      apply isClosed_coinduced.mpr
      change IsClosed (q ⁻¹' (q '' closure (Set.range a)))
      rw [hsat]
      exact isClosed_closure
    have hq_cl : q ⁻¹' closure (q '' Set.range a) = closure (Set.range a) := by
      apply Set.Subset.antisymm
      · intro x hx
        exact hsat.subset (closure_minimal (Set.image_mono subset_closure) hcl_im hx)
      · refine closure_minimal ?_ (isClosed_closure.preimage hq_cont)
        intro x hx
        exact subset_closure ⟨x, hx, rfl⟩
    have hrange : Set.range (fun n : PNat => q (a n)) = q '' Set.range a := by
      ext z
      constructor
      · rintro ⟨n, rfl⟩
        exact ⟨a n, ⟨n, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨n, rfl⟩, rfl⟩
        exact ⟨n, rfl⟩
    obtain ⟨H', hH'⟩ := h (G ⧸ N) (fun n => q (a n)) (fun m n => by rw [ha m n]; rfl)
    let H : Subgroup G :=
      { carrier := q ⁻¹' (H' : Set (G ⧸ N))
        one_mem' := H'.one_mem
        mul_mem' := fun hx hy => H'.mul_mem hx hy
        inv_mem' := fun hx => H'.inv_mem hx }
    refine ⟨H, ?_⟩
    change q ⁻¹' (H' : Set (G ⧸ N)) = closure (Set.range a)
    rw [hH', hrange, hq_cl]
  · intro h K _ _ _ _ _ a ha
    exact h K a ha

end Sub.S3307s35
