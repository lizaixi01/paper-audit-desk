import Mathlib
import Audit.A2745
import Audit.A2745s2

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2745s2

open Audit.A2745 Audit.A2745s2

private theorem lineImage (p q : AuditPlane) :
    ((affineSpan ℝ ({p,q} : Set AuditPlane)) : Set AuditPlane) = planeLine p (q-p) := by
  ext a
  change a ∈ affineSpan ℝ ({p,q} : Set AuditPlane) ↔ ∃ t : ℝ, a = p + t • (q-p)
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
  apply exists_congr
  intro t
  rw [AffineMap.lineMap_apply_module',add_comm,eq_comm]

private theorem fromPoints (P : Finset AuditPlane) (L : AuditLine)
    (hL : L ∈ determinedLines P) : determinedBy P (L : Set AuditPlane) := by
  obtain ⟨a,ha,b,hb,hn,he⟩ := determinedLines_pair hL
  rw [he]
  exact ⟨⟨a,b-a,sub_ne_zero.mpr hn.symm,lineImage a b⟩,a,ha,b,hb,hn,
    subset_affineSpan ℝ _ (by simp),subset_affineSpan ℝ _ (by simp)⟩

private theorem toPoints (P : Finset AuditPlane) (S : Set AuditPlane)
    (hS : determinedBy P S) :
    ∃ L ∈ determinedLines P, (L : Set AuditPlane) = S := by
  classical
  obtain ⟨⟨p,v,_,rfl⟩,a,ha,b,hb,hn,ham,hbm⟩ := hS
  have he : planeLine p v = ((affineSpan ℝ ({p,p+v} : Set AuditPlane)) : Set AuditPlane) := by
    rw [lineImage,add_sub_cancel_left]
  rw [he] at ham hbm ⊢
  refine ⟨affineSpan ℝ ({a,b} : Set AuditPlane), ?_, ?_⟩
  · unfold determinedLines
    apply Finset.mem_image.mpr
    refine ⟨{a,b},Finset.mem_powersetCard.mpr ⟨?_,by simp [hn]⟩,by simp [pairSpan]⟩
    intro x hx
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact ha
    · exact hb
  · rw [affineSpan_pair_eq_of_mem_of_mem_of_ne (k:=ℝ) (p₃:=p) (p₄:=p+v) ham hbm hn]

private theorem numOn (P : Finset AuditPlane) (L : AuditLine) :
    (pointsOn P L).card = Set.ncard ((P : Set AuditPlane) ∩ (L : Set AuditPlane)) := by
  classical
  rw [← Set.ncard_coe_finset]
  congr 1
  ext x
  simp [pointsOn]

private theorem counts (P : Finset AuditPlane) (r : ℕ) :
    (richLines P r).card = richCount P r := by
  classical
  rw [← Set.ncard_coe_finset,richCount]
  apply Set.ncard_congr (fun (L : AuditLine) _ => (L : Set AuditPlane))
  · intro L h
    obtain ⟨hL,hc⟩ := Finset.mem_filter.mp h
    exact ⟨fromPoints P L hL,(numOn P L).symm.trans hc⟩
  · intro L K _ _ h
    exact SetLike.coe_injective h
  · rintro S ⟨hS,hc⟩
    obtain ⟨L,hL,rfl⟩ := toPoints P S hS
    exact ⟨L,Finset.mem_filter.mpr ⟨hL,(numOn P L).trans hc⟩,rfl⟩

private theorem finiteSum (P : Finset AuditPlane) :
    (∑' r : ℕ, if 2 ≤ r then r * richCount P r else 0) =
      ∑ r ∈ Finset.Icc 2 P.card, r * (richLines P r).card := by
  classical
  rw [tsum_eq_sum (s:=Finset.Icc 2 P.card)]
  · apply Finset.sum_congr rfl
    intro r hr
    rw [if_pos (Finset.mem_Icc.mp hr).1,counts]
  · intro r hr
    by_cases h : 2 ≤ r
    · have hh : P.card < r := by
        apply lt_of_not_ge
        intro ge
        exact hr (Finset.mem_Icc.mpr ⟨h,ge⟩)
      have empty : richLines P r = ∅ := by
        apply Finset.eq_empty_of_forall_notMem
        intro L hL
        have he : (pointsOn P L).card = r := (Finset.mem_filter.mp hL).2
        have hb : (pointsOn P L).card ≤ P.card := Finset.card_filter_le _ _
        omega
      rw [if_pos h,← counts,empty,Finset.card_empty,mul_zero]
    · rw [if_neg h]

private theorem incident (P : Finset AuditPlane) (p : AuditPlane) :
    (linesThrough P p).card = dCount P p := by
  classical
  rw [← Set.ncard_coe_finset,dCount]
  apply Set.ncard_congr (fun (L : AuditLine) _ => (L : Set AuditPlane))
  · intro L h
    obtain ⟨hL,hp⟩ := Finset.mem_filter.mp h
    exact ⟨fromPoints P L hL,hp⟩
  · intro L K _ _ h
    exact SetLike.coe_injective h
  · rintro S ⟨hS,hp⟩
    obtain ⟨L,hL,rfl⟩ := toPoints P S hS
    exact ⟨L,Finset.mem_filter.mpr ⟨hL,hp⟩,rfl⟩

theorem solution : Audit.A2745.claim_2 ↔ Audit.A2745s2.claim_1 := by
  constructor
  · intro h _ P _
    rw [finiteSum,← h P]
    exact Finset.sum_congr rfl fun p _ => (incident P p).symm
  · intro h P
    rw [← finiteSum,← h P.card P rfl]
    exact Finset.sum_congr rfl fun p _ => incident P p

end Sub.S2745s2
