import Mathlib
import Audit.A3304
import Audit.A3304s5

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3304s5

set_option maxHeartbeats 100000 in
theorem pivot_eq (n r : ℕ) (f : Finset (Finset (Fin n))) (A : Finset (Fin n)) :
    Audit.A3304.pivotCount n r f A = Audit.A3304s5.r_pivot_count n f A r := by
  classical
  unfold Audit.A3304.pivotCount Audit.A3304s5.r_pivot_count
  apply congrArg Finset.card
  ext X
  simp only [Finset.mem_filter]
  unfold Audit.A3304.IsPivot Audit.A3304.PivotWitness
  constructor
  · rintro ⟨hx,B,_,_,hB,Y,hYr,hYA,hBy⟩
    refine ⟨hx,Y,Finset.mem_powersetCard.mpr ⟨?_,hYr⟩,B,hB,hBy⟩
    intro y hy
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,fun h => Finset.disjoint_left.mp hYA hy h⟩
  · rintro ⟨hx,Y,hY,B,hB,hBy⟩
    obtain ⟨hsub,hcard⟩ := Finset.mem_powersetCard.mp hx
    obtain ⟨hYs,hYr⟩ := Finset.mem_powersetCard.mp hY
    refine ⟨hx,B,hcard,hsub,hB,Y,hYr,?_,hBy⟩
    exact Finset.disjoint_left.mpr (fun y hy ha => (Finset.mem_sdiff.mp (hYs hy)).2 ha)

set_option maxHeartbeats 100000 in
theorem flex_equiv (n r : ℕ) (γ : ℝ) (f : Finset (Finset (Fin n))) :
    (¬ Audit.A3304.HasFlexible n r γ f) ↔ ∀ A ∈ f, ¬ Audit.A3304s5.is_flexible n f A r γ := by
  unfold Audit.A3304.HasFlexible Audit.A3304s5.is_flexible
  constructor
  · intro h A hA hflex
    apply h
    exact ⟨A,hA,by rw [pivot_eq]; exact hflex.2⟩
  · intro h hf
    obtain ⟨A,hA,hflex⟩ := hf
    exact h A hA ⟨hA,by rw [← pivot_eq]; exact hflex⟩

set_option maxHeartbeats 100000 in
theorem solution : Audit.A3304.claim_5 ↔ Audit.A3304s5.claim_1 := by
  unfold Audit.A3304.claim_5 Audit.A3304s5.claim_1
  constructor
  · intro h r n γ hg hγ f hf hsize
    have hsize' : ∀ A ∈ f, A.card ≤ n/2 := fun A ha => by have hh := hsize A ha; omega
    have hh := h n r γ hg hγ f ((flex_equiv n r γ f).mpr hf) hsize'
    unfold Audit.A3304.LubellMass at hh
    unfold Audit.A3304s5.lubell_mass
    simpa only [div_eq_mul_inv] using hh
  · intro h n r γ hg hγ f hf hsize
    have hsize' : ∀ A ∈ f, 2*A.card ≤ n := fun A ha => by have hh := hsize A ha; omega
    have hh := h r n γ hg hγ f ((flex_equiv n r γ f).mp hf) hsize'
    unfold Audit.A3304s5.lubell_mass at hh
    unfold Audit.A3304.LubellMass
    simpa only [div_eq_mul_inv] using hh

end Sub.S3304s5
