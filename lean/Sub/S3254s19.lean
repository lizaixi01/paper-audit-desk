import Mathlib
import Audit.A3254
import Audit.A3254s19

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3254s19

open Finset Audit.A3254s19
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]

private def graphOf (ab : F × F) : Set (F × F) :=
  {p | p.2 = ab.1 + ab.2 * p.1}

private theorem graphInj : Function.Injective (@graphOf F _) := by
  rintro ⟨a,b⟩ ⟨c,d⟩ h
  have h0 : ((0:F),a) ∈ graphOf (c,d) := by rw [← h]; simp [graphOf]
  have h1 : ((1:F),a+b) ∈ graphOf (c,d) := by rw [← h]; simp [graphOf]
  simp [graphOf] at h0 h1
  subst c
  rw [add_left_cancel h1]

private theorem points (A B C : Finset F) :
    {p : F × F | p.1 ∈ C ∧ ∃ a ∈ A, ∃ b ∈ B, ∃ c ∈ C, p.2 = a + b*c} =
      (point_set F A B C : Set (F × F)) := by
  ext p
  simp only [point_set, AplusBC, Set.mem_setOf_eq, mem_coe, mem_product, mem_image]
  constructor
  · rintro ⟨h, a,ha,b,hb,c,hc,hp⟩
    exact ⟨h,⟨a,b,c⟩,⟨ha,hb,hc⟩,hp.symm⟩
  · rintro ⟨h,⟨a,b,c⟩,⟨ha,hb,hc⟩,hp⟩
    exact ⟨h,a,ha,b,hb,c,hc,hp.symm⟩

private theorem lines (A B : Finset F) :
    {l : Set (F × F) | ∃ a ∈ A, ∃ b ∈ B, l = {p | p.2 = a + b * p.1}} =
      graphOf '' (line_set F A B : Set (F × F)) := by
  ext l
  simp only [Set.mem_setOf_eq, Set.mem_image, line_set, mem_coe, mem_product]
  constructor
  · rintro ⟨a,ha,b,hb,rfl⟩
    exact ⟨⟨a,b⟩,⟨ha,hb⟩,rfl⟩
  · rintro ⟨⟨a,b⟩,⟨ha,hb⟩,rfl⟩
    exact ⟨a,ha,b,hb,rfl⟩

private theorem oneLine (P : Finset (F × F)) (ab : F × F) :
    {p : F × F | p ∈ (P : Set _) ∧ p ∈ graphOf ab}.ncard = points_on_line F ab P := by
  unfold points_on_line
  rw [← Set.ncard_coe_finset]
  congr 1
  ext x
  simp [graphOf]

private theorem allLines (P L : Finset (F × F)) :
    {ql : (F × F) × Set (F × F) |
       ql.1 ∈ (P : Set _) ∧ ql.2 ∈ graphOf '' (L : Set _) ∧ ql.1 ∈ ql.2}.ncard =
      incidence_count F P L := by
  unfold incidence_count
  rw [← Set.ncard_coe_finset]
  symm
  refine Set.ncard_congr (fun t _ => (t.1, graphOf t.2)) ?_ ?_ ?_
  · rintro ⟨p,ab⟩ h
    obtain ⟨ht,hp⟩ := mem_filter.mp h
    obtain ⟨ha,hb⟩ := mem_product.mp ht
    exact ⟨ha,⟨ab,hb,rfl⟩,hp⟩
  · rintro ⟨p,x⟩ ⟨q,y⟩ _ _ h
    have hp : p = q := congrArg Prod.fst h
    have he : graphOf x = graphOf y := congrArg Prod.snd h
    exact Prod.ext hp (graphInj he)
  · rintro ⟨p,l⟩ ⟨hp,⟨ab,hab,h⟩,hl⟩
    change graphOf ab = l at h
    subst l
    exact ⟨(p,ab),mem_filter.mpr ⟨mem_product.mpr ⟨hp,hab⟩,hl⟩,rfl⟩

private def original (A B C : Finset F) : Prop :=
  let P : Set (F × F) :=
    {p : F × F | p.1 ∈ C ∧ ∃ a ∈ A, ∃ b ∈ B, ∃ c ∈ C, p.2 = a + b * c}
  let L : Set (Set (F × F)) :=
    {l : Set (F × F) | ∃ a ∈ A, ∃ b ∈ B, l = {p : F × F | p.2 = a + b * p.1}}
  Set.ncard L = A.card * B.card ∧
  (∀ l ∈ L, Set.ncard {p : F × F | p ∈ P ∧ p ∈ l} = C.card) ∧
  Set.ncard {ql : (F × F) × Set (F × F) | ql.1 ∈ P ∧ ql.2 ∈ L ∧ ql.1 ∈ ql.2} =
    A.card * B.card * C.card

private theorem bridge (A B C : Finset F) : original A B C ↔
    (∀ ab ∈ line_set F A B, points_on_line F ab (point_set F A B C) = C.card) ∧
      incidence_count F (point_set F A B C) (line_set F A B) = A.card * B.card * C.card := by
  unfold original
  simp only [points,lines,allLines,Set.ncard_image_of_injective _ graphInj,
    Set.ncard_coe_finset, Set.forall_mem_image, oneLine]
  have hh : (line_set F A B).card = A.card * B.card := card_product _ _
  simp only [hh, true_and]
  rfl

theorem solution : Audit.A3254.claim_19 ↔ Audit.A3254s19.claim_1 := by
  constructor
  · intro h F _ _ A B C
    exact (bridge A B C).mp (h F A B C)
  · intro h F _ A B C
    exact (bridge A B C).mpr (h F A B C)

end Sub.S3254s19
