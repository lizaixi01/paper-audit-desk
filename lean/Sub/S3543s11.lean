import Mathlib
import Audit.A3543
import Audit.A3543s11

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3543s11

open Audit.A3543

variable {A : Type} [Ring A]

private def Products (I : TwoSidedIdeal A) (x : A) : Prop :=
    ∃ (n : ℕ) (a b : Fin n → A), (∀ i, a i ∈ I ∧ b i ∈ I) ∧ x = ∑ i, a i * b i

private theorem generated (I : TwoSidedIdeal A) {x : A} (h : x ∈ twoSidedIdealMul I I) :
    Products I x := by
  refine TwoSidedIdeal.span_induction (p := fun y _ => Products I y) ?_ ?_ ?_ ?_ ?_ ?_ h
  · rintro _ ⟨a,ha,b,hb,rfl⟩
    exact ⟨1, fun _ => a, fun _ => b, fun _ => ⟨ha,hb⟩,by simp⟩
  · exact ⟨0,fun _ => 0,fun _ => 0,fun _ => ⟨I.zero_mem,I.zero_mem⟩,by simp⟩
  · rintro x y _ _ ⟨n,a,b,h,rfl⟩ ⟨m,c,d,g,rfl⟩
    refine ⟨n+m, Fin.append a c,Fin.append b d,?_,?_⟩
    · intro i
      refine Fin.addCases ?_ ?_ i
      · intro j
        simpa only [Fin.append_left] using h j
      · intro j
        simpa only [Fin.append_right] using g j
    · rw [Fin.sum_univ_add]
      simp only [Fin.append_left, Fin.append_right]
  · rintro x _ ⟨n,a,b,h,rfl⟩
    refine ⟨n,fun i => -a i,b,fun i => ⟨I.neg_mem (h i).1,(h i).2⟩,?_⟩
    simp only [neg_mul, Finset.sum_neg_distrib]
  · rintro u x _ ⟨n,a,b,h,rfl⟩
    refine ⟨n,fun i => u * a i,b,fun i => ⟨I.mul_mem_left _ _ (h i).1,(h i).2⟩,?_⟩
    simp only [Finset.mul_sum,mul_assoc]
  · rintro u x _ ⟨n,a,b,h,rfl⟩
    refine ⟨n,a,fun i => b i * u,fun i => ⟨(h i).1,I.mul_mem_right _ _ (h i).2⟩,?_⟩
    simp only [Finset.sum_mul,mul_assoc]

private theorem idem (I : TwoSidedIdeal A) :
    twoSidedIdealMul I I = I ↔ ∀ x ∈ I, Products I x := by
  constructor
  · intro e x hx
    exact generated I (show x ∈ twoSidedIdealMul I I by rwa [e])
  · intro f
    apply le_antisymm
    · apply TwoSidedIdeal.span_le.mpr
      rintro _ ⟨a,ha,b,hb,rfl⟩
      exact I.mul_mem_left _ _ hb
    · intro x hx
      obtain ⟨n,a,b,h,rfl⟩ := f x hx
      refine Finset.sum_induction _ (fun z => z ∈ twoSidedIdealMul I I)
        (fun _ _ p q => (twoSidedIdealMul I I).add_mem p q) (twoSidedIdealMul I I).zero_mem ?_
      intro i _
      exact TwoSidedIdeal.subset_span (show ∃ x ∈ I, ∃ y ∈ I, a i * b i = x*y from
        ⟨_,(h i).1,_,(h i).2,rfl⟩)

theorem solution : Audit.A3543.claim_11 ↔ Audit.A3543s11.claim_1 := by
  unfold Audit.A3543.claim_11
  simp only [idem]
  exact ⟨fun h R _ S f l r => h R S r l,fun h R _ S f r l => h R S f l r⟩

end Sub.S3543s11
