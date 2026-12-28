import Mathlib
import Audit.A2947
import Audit.A2947s3

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2947s3

open Finset Audit.A2947

private noncomputable def occ {k n : ℕ} (p : Equiv.Perm (Fin k)) (q : Equiv.Perm (Fin n)) :
    Finset (Fin k → Fin n) := by
  classical
  exact univ.filter fun a => StrictMono a ∧ ∀ i j, p i < p j ↔ q (a i) < q (a j)

private theorem mem_occ {k n : ℕ} (p : Equiv.Perm (Fin k)) (q : Equiv.Perm (Fin n)) (a : Fin k → Fin n) :
    a ∈ occ p q ↔ StrictMono a ∧ ∀ i j, p i < p j ↔ q (a i) < q (a j) := by
  simp [occ]

private theorem occ_card {k n : ℕ} (p : Equiv.Perm (Fin k)) (q : Equiv.Perm (Fin n)) :
    (occ p q).card = classicalCount k p n q := by
  classical
  unfold classicalCount meshCount meshOccs
  apply card_bij (fun a _ => univ.image a)
  · intro a ha
    obtain ⟨hm,hrel⟩ := (mem_occ p q a).mp ha
    have hc : (univ.image a).card = k := by
      rw [card_image_of_injective _ hm.injective,card_univ,Fintype.card_fin]
    have he := orderEmbOfFin_unique hc (fun i => mem_image_of_mem a (mem_univ i)) hm
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,hc⟩,hc,?_,?_⟩
    · intro i j
      simpa only [← he] using (hrel i j).symm
    · intro x _
      exact notMem_empty _
  · intro a ha b hb h
    have ma := ((mem_occ p q a).mp ha).1
    have mb := ((mem_occ p q b).mp hb).1
    have hc : (univ.image a).card = k := by
      rw [card_image_of_injective _ ma.injective,card_univ,Fintype.card_fin]
    have ha' := orderEmbOfFin_unique hc (fun i => mem_image_of_mem a (mem_univ i)) ma
    have hb' := orderEmbOfFin_unique hc (f := b) (by intro i; rw [h]; exact mem_image_of_mem b (mem_univ i)) mb
    exact ha'.trans hb'.symm
  · intro S hS
    obtain ⟨hc,hrel,_⟩ := (mem_filter.mp hS).2
    refine ⟨S.orderEmbOfFin hc, (mem_occ _ _ _).mpr ⟨(S.orderEmbOfFin hc).strictMono,?_⟩, S.image_orderEmbOfFin_univ hc⟩
    intro i j
    exact (hrel i j).symm

open Audit.A2947s3

private theorem pairstat {k n : ℕ} (p : Equiv.Perm (Fin k)) (q : Equiv.Perm (Fin n)) :
    classicalCount k p n q = classicalPatternOccurrenceCount k n p q := by
  classical
  rw [← occ_card]
  unfold classicalPatternOccurrenceCount
  apply card_bij (fun a _ => (a, fun i => q (a (p.symm i))))
  · intro a ha
    obtain ⟨hm,hrel⟩ := (mem_occ p q a).mp ha
    refine mem_filter.mpr ⟨mem_univ _,fun _ _ h => hm h,?_,?_⟩
    · intro i j h
      exact (hrel _ _).mp (by simpa only [Equiv.apply_symm_apply] using h)
    · intro i
      simp only [Equiv.symm_apply_apply]
  · intro a _ b _ h
    exact congrArg Prod.fst h
  · rintro ⟨a,b⟩ hab
    obtain ⟨ha,hb,h⟩ := (mem_filter.mp hab).2
    have hmono : StrictMono b := fun _ _ h => hb _ _ h
    have e : ∀ i, q (a i) = b (p i) := h
    refine ⟨a, (mem_occ _ _ _).mpr ⟨fun _ _ h => ha _ _ h,?_⟩, ?_⟩
    · intro i j
      rw [e,e]
      exact hmono.lt_iff_lt.symm
    · refine Prod.ext rfl ?_
      funext i
      simp only [e, Equiv.apply_symm_apply]

private theorem leftstat {n : ℕ} (q : Equiv.Perm (Fin n)) :
    lmax q = leftToRightMaximumCount n q := by
  unfold lmax leftToRightMaximumCount
  congr 1
  ext j
  rw [mem_filter, mem_filter]
  refine and_congr_right fun _ => ?_
  simp only [Q2, Finset.eq_empty_iff_forall_notMem, mem_filter, mem_univ, true_and]
  constructor
  · intro h i hij
    exact lt_of_le_of_ne (le_of_not_gt (fun h' => h i ⟨hij,h'⟩)) (q.injective.ne hij.ne)
  · intro h i h'
    exact not_lt_of_ge (h i h'.1).le h'.2

private theorem shift (n : ℕ) (f : ℕ → ℂ) :
    (∑ m ∈ Icc 1 n, f m) = ∑ m ∈ range n, f (m+1) := by
  symm
  apply sum_bij (fun m _ => m+1)
  · intro m hm
    rw [mem_range] at hm
    exact mem_Icc.mpr ⟨Nat.succ_pos _,hm⟩
  · intro _ _ _ _ h
    exact Nat.succ.inj h
  · intro m hm
    rw [mem_Icc] at hm
    exact ⟨m-1,mem_range.mpr (by omega), Nat.sub_add_cancel hm.1⟩
  · intro _ _
    rfl

theorem solution : Audit.A2947.claim_3 ↔ Audit.A2947s3.claim_1 := by
  unfold Audit.A2947.claim_3 Audit.A2947s3.claim_1
  refine forall_congr' fun n => forall_congr' fun q => ?_
  rw [leftstat,shift]
  simp only [Nat.succ_pos, dite_true, sum_filter, pairstat, Nat.add_sub_cancel, Fin.last]

end Sub.S2947s3
