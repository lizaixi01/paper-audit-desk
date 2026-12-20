import Mathlib
import Audit.A2745
import Audit.A2745s3

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2745s3

open Audit.A2745 Audit.A2745s3

set_option maxHeartbeats 100000 in
theorem equation_collinear (a b c : ℝ) (hab : a ≠ 0 ∨ b ≠ 0) :
    Collinear ℝ ({p : ℝ × ℝ | a*p.1+b*p.2=c} : Set (ℝ × ℝ)) := by
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  by_cases ha : a = 0
  · have hb := hab.resolve_left (fun h => h ha)
    refine ⟨(0,c/b),(1,0),?_⟩
    intro x hx
    change a*x.1+b*x.2=c at hx
    rw [ha,zero_mul,zero_add] at hx
    refine ⟨x.1,Prod.ext ?_ ?_⟩
    · change x.1 = x.1*1+0
      ring
    · change x.2 = x.1*0+c/b
      rw [mul_zero,zero_add]
      exact (eq_div_iff hb).mpr (by rw [mul_comm]; exact hx)
  · refine ⟨(c/a,0),(-b/a,1),?_⟩
    intro x hx
    change a*x.1+b*x.2=c at hx
    refine ⟨x.2,Prod.ext ?_ ?_⟩
    · change x.1 = x.2*(-b/a)+c/a
      field_simp [ha]
      nlinarith [hx]
    · change x.2 = x.2*1+0
      ring

set_option maxHeartbeats 100000 in
theorem eqline_pair (a b c : ℝ) (hab : a ≠ 0 ∨ b ≠ 0) (p q : ℝ × ℝ)
    (hp : a*p.1+b*p.2=c) (hq : a*q.1+b*q.2=c) (hne : p ≠ q) :
    (↑(affineSpan ℝ ({p,q} : Set (ℝ × ℝ))) : Set (ℝ × ℝ)) = {x | a*x.1+b*x.2=c} := by
  ext x
  constructor
  · intro hx
    change x ∈ affineSpan ℝ ({p,q} : Set (ℝ × ℝ)) at hx
    obtain ⟨r,rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hx
    rw [AffineMap.lineMap_apply_module]
    change a*((1-r)*p.1+r*q.1)+b*((1-r)*p.2+r*q.2)=c
    calc
      _ = (1-r)*(a*p.1+b*p.2)+r*(a*q.1+b*q.2) := by ring
      _ = c := by rw [hp,hq]; ring
  · intro hx
    exact (equation_collinear a b c hab).mem_affineSpan_of_mem_of_ne hp hq hx hne

set_option maxHeartbeats 100000 in
theorem pair_isLine (p q : ℝ × ℝ) (hne : p ≠ q) :
    IsLine (↑(affineSpan ℝ ({p,q} : Set (ℝ × ℝ))) : Set (ℝ × ℝ)) := by
  let a := q.2-p.2
  let b := p.1-q.1
  let c := a*p.1+b*p.2
  have hab : a ≠ 0 ∨ b ≠ 0 := by
    by_contra h
    push_neg at h
    apply hne
    apply Prod.ext
    · exact sub_eq_zero.mp h.2
    · exact (sub_eq_zero.mp h.1).symm
  refine ⟨a,b,c,hab,eqline_pair a b c hab p q rfl ?_ hne⟩
  dsimp [a,b,c]
  ring

set_option maxHeartbeats 100000 in
theorem collinear_line (S : Set (ℝ × ℝ)) :
    Collinear ℝ S ↔ ∃ L : Set (ℝ × ℝ), IsLine L ∧ S ⊆ L := by
  constructor
  · intro h
    obtain ⟨p,v,hv⟩ := (collinear_iff_exists_forall_eq_smul_vadd S).mp h
    by_cases hz : v = 0
    · refine ⟨{x | x.1 = p.1},?_,?_⟩
      · refine ⟨1,0,p.1,Or.inl one_ne_zero,?_⟩
        ext x
        simp only [Set.mem_setOf_eq,one_mul,zero_mul,add_zero]
      · intro x hx
        obtain ⟨r,rfl⟩ := hv x hx
        change (r • v + p).1 = p.1
        rw [hz,smul_zero,zero_add]
    · let a := v.2
      let b := -v.1
      let c := a*p.1+b*p.2
      have hab : a ≠ 0 ∨ b ≠ 0 := by
        by_contra h
        push_neg at h
        apply hz
        apply Prod.ext
        · exact neg_eq_zero.mp h.2
        · exact h.1
      refine ⟨{x | a*x.1+b*x.2=c},⟨a,b,c,hab,rfl⟩,?_⟩
      intro x hx
      obtain ⟨r,rfl⟩ := hv x hx
      change a*(r*v.1+p.1)+b*(r*v.2+p.2)=c
      dsimp [a,b,c]
      ring
  · rintro ⟨L,⟨a,b,c,hab,rfl⟩,hs⟩
    exact (equation_collinear a b c hab).subset hs

set_option maxHeartbeats 100000 in
theorem noncollinear_bridge (P : Finset (ℝ × ℝ)) :
    (¬ Collinear ℝ (P : Set (ℝ × ℝ))) ↔ NonCollinear P := by
  rw [collinear_line]
  unfold NonCollinear
  rfl

set_option maxHeartbeats 100000 in
theorem line_image (P : Finset (ℝ × ℝ)) (x : ℝ × ℝ) :
    (fun L : AuditLine => (L : Set (ℝ × ℝ))) '' (↑(linesThrough P x) : Set AuditLine) =
      {L ∈ Audit.A2745s3.determinedLines P | x ∈ L} := by
  classical
  ext L
  constructor
  · rintro ⟨A,hA,rfl⟩
    change A ∈ linesThrough P x at hA
    obtain ⟨hd,hx⟩ := Finset.mem_filter.mp hA
    obtain ⟨U,hU,rfl⟩ := Finset.mem_image.mp hd
    obtain ⟨hUP,hUc⟩ := Finset.mem_powersetCard.mp hU
    obtain ⟨p,q,hne,rfl⟩ := Finset.card_eq_two.mp hUc
    change (IsLine (↑(pairSpan {p,q}) : Set (ℝ × ℝ)) ∧
      2 ≤ ((P : Set (ℝ × ℝ)) ∩ (pairSpan {p,q} : Set (ℝ × ℝ))).ncard) ∧ x ∈ pairSpan {p,q}
    have hs : (P : Set (ℝ × ℝ)) ∩ (pairSpan {p,q} : Set (ℝ × ℝ)) |>.Finite :=
      P.finite_toSet.subset Set.inter_subset_left
    have he : pairSpan ({p,q} : Finset (ℝ × ℝ)) = affineSpan ℝ ({p,q} : Set (ℝ × ℝ)) := by
      simp only [pairSpan,Finset.coe_insert,Finset.coe_singleton]
    rw [he] at hx hs ⊢
    refine ⟨⟨pair_isLine p q hne,?_⟩,hx⟩
    apply (Set.one_lt_ncard hs).mpr
    exact ⟨p,⟨hUP (by simp),left_mem_affineSpan_pair ℝ p q⟩,q,⟨hUP (by simp),right_mem_affineSpan_pair ℝ p q⟩,hne⟩
  · rintro ⟨⟨hL,hc⟩,hx⟩
    have hs : ((P : Set (ℝ × ℝ)) ∩ L).Finite := P.finite_toSet.subset Set.inter_subset_left
    obtain ⟨p,⟨hpP,hpL⟩,q,⟨hqP,hqL⟩,hne⟩ := (Set.one_lt_ncard hs).mp hc
    obtain ⟨a,b,c,hab,rfl⟩ := hL
    let A := pairSpan ({p,q} : Finset (ℝ × ℝ))
    have he : (A : Set (ℝ × ℝ)) = {y | a*y.1+b*y.2=c} := by
      simpa only [A,pairSpan,Finset.coe_insert,Finset.coe_singleton] using eqline_pair a b c hab p q hpL hqL hne
    refine ⟨A,?_,he⟩
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_image.mpr ⟨{p,q},?_,rfl⟩,?_⟩
    · exact Finset.mem_powersetCard.mpr ⟨by intro z hz; simp only [Finset.mem_insert,Finset.mem_singleton] at hz; rcases hz with rfl|rfl; exact hpP; exact hqP,Finset.card_eq_two.mpr ⟨p,q,hne,rfl⟩⟩
    · change x ∈ (A : Set (ℝ × ℝ))
      rw [he]
      exact hx

set_option maxHeartbeats 100000 in
theorem incident_count (P : Finset (ℝ × ℝ)) (x : ℝ × ℝ) :
    incidentLineNumber P x = (linesThrough P x).card := by
  unfold incidentLineNumber
  rw [← line_image]
  rw [Set.ncard_image_of_injective _ SetLike.coe_injective,Set.ncard_coe_finset]

set_option maxHeartbeats 100000 in
theorem solution : Audit.A2745.claim_3 ↔ Audit.A2745s3.claim_1 := by
  unfold Audit.A2745.claim_3 Audit.A2745s3.claim_1
  constructor
  · intro h n P hn hnc
    subst n
    obtain ⟨x,hx,hle⟩ := h P ((noncollinear_bridge P).mpr hnc)
    exact ⟨x,hx,by rw [incident_count]; exact hle⟩
  · intro h P hnc
    obtain ⟨x,hx,hle⟩ := h P.card P rfl ((noncollinear_bridge P).mp hnc)
    exact ⟨x,hx,by rw [← incident_count]; exact hle⟩

end Sub.S2745s3
