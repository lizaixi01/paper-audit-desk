import Mathlib
import Audit.A3081
import Audit.A3081s28

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3081s28

open Finset

private theorem compress_agrees {i j : ℕ} (hij : i ≠ j) (A : Finset ℕ) :
    UV.compress ({j} : Finset ℕ) {i} A = Audit.A3081s28.shiftOne i j A := by
  unfold Audit.A3081s28.shiftOne
  by_cases h : i ∈ A ∧ j ∉ A
  · rw [UV.compress_of_disjoint_of_le (disjoint_singleton_left.mpr h.2)
      (singleton_subset_iff.mpr h.1),if_pos h]
    change (A ∪ {j}) \ {i} = insert j (A.erase i)
    rw [union_singleton,sdiff_singleton_eq_erase,erase_insert_of_ne (Ne.symm hij)]
  · unfold UV.compress
    rw [if_neg h,if_neg]
    intro q
    exact h ⟨singleton_subset_iff.mp q.2,disjoint_singleton_left.mp q.1⟩

private theorem shift_agrees {i j : ℕ} (hij : i ≠ j) (F : Finset (Finset ℕ)) :
    Audit.A3081.moveF i j F = Audit.A3081s28.shiftFamily i j F := by
  unfold Audit.A3081.moveF Audit.A3081s28.shiftFamily
  ext A
  rw [UV.mem_compression,mem_image]
  constructor
  · intro h
    rcases h with ⟨hA,hc⟩ | ⟨hA,B,hB,hc⟩
    · exact ⟨A,hA,if_pos ((compress_agrees hij A) ▸ hc)⟩
    · rw [compress_agrees hij B] at hc
      exact ⟨B,hB,(if_neg (hc.symm ▸ hA)).trans hc⟩
  · intro ⟨B,hB,h⟩
    by_cases hs : Audit.A3081s28.shiftOne i j B ∈ F
    · rw [if_pos hs] at h
      subst A
      exact Or.inl ⟨hB,(compress_agrees hij B).symm ▸ hs⟩
    · rw [if_neg hs] at h
      exact Or.inr ⟨h ▸ hs,B,hB,(compress_agrees hij B).trans h⟩

private theorem reach_agrees (n : ℕ) (F H : Finset (Finset ℕ)) :
    Audit.A3081.movePath 2 n F H ↔ Audit.A3081s28.Reach n F H := by
  unfold Audit.A3081.movePath
  constructor
  · intro h
    induction h with
    | refl => exact Audit.A3081s28.Reach.start
    | tail prior step ih =>
      obtain ⟨i,j,hj,hji,hin,he⟩ := step
      exact ((shift_agrees hji.ne' _).symm.trans he) ▸
        Audit.A3081s28.Reach.step i j ih hj hji hin
  · intro h
    induction h with
    | start => exact Relation.ReflTransGen.refl
    | step i j prior hj hji hin ih =>
      exact Relation.ReflTransGen.tail ih ⟨i,j,hj,hji,hin,shift_agrees hji.ne' _⟩

private theorem nonstar_agrees (n : ℕ) (F : Finset (Finset ℕ)) :
    (¬ Audit.A3081.hasCenter n F) ↔ ∀ x ∈ Icc 1 n, ∃ A ∈ F, x ∉ A := by
  unfold Audit.A3081.hasCenter Audit.A3081.initialN
  constructor
  · intro h x hx
    by_contra hn
    apply h
    refine ⟨x,hx,?_⟩
    intro A hA
    by_contra hxA
    exact hn ⟨A,hA,hxA⟩
  · intro h ⟨x,hx,hall⟩
    obtain ⟨A,hA,hxA⟩ := h x hx
    exact hxA (hall A hA)

private theorem intersect_agrees (F : Finset (Finset ℕ)) :
    Audit.A3081.meetsFam F ↔ ∀ A ∈ F, ∀ B ∈ F, (A ∩ B).Nonempty := by
  constructor
  · intro h A hA B hB
    exact not_disjoint_iff_nonempty_inter.mp (h hA hB)
  · intro h A hA B hB
    exact not_disjoint_iff_nonempty_inter.mpr (h A hA B hB)

private theorem erase_agrees (r : ℕ) :
    (Audit.A3081.initialN (r+1)).erase 2 = insert 1 (Icc 3 (r+1)) := by
  unfold Audit.A3081.initialN
  ext x
  rw [mem_erase,mem_Icc,mem_insert,mem_Icc]
  constructor
  · intro ⟨h2,hlo,hhi⟩
    by_cases h1 : x = 1
    · exact Or.inl h1
    · have hb : 2 ≤ x := Nat.succ_le_of_lt (lt_of_le_of_ne hlo (Ne.symm h1))
      exact Or.inr ⟨Nat.succ_le_of_lt (lt_of_le_of_ne hb h2.symm),hhi⟩
  · intro h
    rcases h with rfl | ⟨hlo,hhi⟩
    · exact ⟨Nat.ne_of_lt (Nat.lt_succ_self 1),le_rfl,Nat.succ_le_succ (Nat.zero_le r)⟩
    · exact ⟨(lt_of_lt_of_le (Nat.lt_succ_self 2) hlo).ne',
        (Nat.succ_le_succ (Nat.zero_le 2)).trans hlo,hhi⟩

private theorem core_agrees {n r : ℕ} (hrn : r + 1 ≤ n) (H : Finset (Finset ℕ)) :
    Audit.A3081.coreFam r ⊆ H ∪ Audit.A3081.pairFam n r ↔
      ∀ A ∈ (Icc 1 (r + 1)).powersetCard r, A ∈ H ∨ (1 ∈ A ∧ 2 ∈ A) := by
  unfold Audit.A3081.coreFam Audit.A3081.pairFam Audit.A3081.layer Audit.A3081.initialN
  constructor
  · intro h A hA
    rcases mem_union.mp (h hA) with hH | hpair
    · exact Or.inl hH
    · exact Or.inr (mem_filter.mp hpair).2
  · intro h A hA
    apply mem_union.mpr
    rcases h A hA with hH | hpair
    · exact Or.inl hH
    · have ha := mem_powersetCard.mp hA
      have hsub : A ⊆ Icc 1 n := by
        intro x hx
        obtain ⟨hl,hu⟩ := mem_Icc.mp (ha.1 hx)
        exact mem_Icc.mpr ⟨hl,hu.trans hrn⟩
      exact Or.inr (mem_filter.mpr ⟨mem_powersetCard.mpr ⟨hsub,ha.2⟩,hpair⟩)

private theorem stable_agrees (n : ℕ) (H : Finset (Finset ℕ)) :
    Audit.A3081.shiftedFrom 2 n H ↔
      ∀ i j : ℕ, 2 ≤ j → j < i → i ≤ n → Audit.A3081s28.shiftFamily i j H = H := by
  constructor
  · intro h i j hj hji hin
    rw [← shift_agrees hji.ne']
    exact h hj hji hin
  · intro h i j hj hji hin
    rw [shift_agrees hji.ne']
    exact h i j hj hji hin

set_option maxHeartbeats 100000 in
theorem solution : Audit.A3081.claim_28 ↔ Audit.A3081s28.claim_1 := by
  unfold Audit.A3081.claim_28 Audit.A3081s28.claim_1 Audit.A3081.specialC
  constructor
  · intro first n r hr hn F hF hI hN hone H hpath hstable
    have hrn : r + 1 ≤ n := Nat.succ_le_of_lt
      ((Nat.le_add_right r r).trans_lt ((two_mul r) ▸ hn))
    have h2n : 2 ∈ Icc 1 n := mem_Icc.mpr ⟨Nat.succ_le_succ (Nat.zero_le 1),hr.trans
      ((Nat.le_succ r).trans hrn)⟩
    obtain ⟨A,hA,h2A⟩ := hN 2 h2n
    have hstay : Audit.A3081s28.shiftOne 2 1 A = A := by
      unfold Audit.A3081s28.shiftOne
      rw [if_neg (fun q => h2A q.1)]
    have hshift : A ∈ Audit.A3081s28.shiftFamily 2 1 F := by
      unfold Audit.A3081s28.shiftFamily
      have hsA : Audit.A3081s28.shiftOne 2 1 A ∈ F := by
        rw [hstay]
        exact hA
      exact mem_image.mpr ⟨A,hA,if_pos hsA⟩
    have hone' : ∀ A ∈ Audit.A3081.moveF 2 1 F, 1 ∈ A := by
      rw [shift_agrees (Nat.succ_ne_self 1)]
      exact hone
    obtain ⟨hC,hB,hcore⟩ := first n r hr hn F hF ((intersect_agrees F).mpr hI)
      ((nonstar_agrees n F).mpr hN) hone' H ((reach_agrees n F H).mpr hpath)
      ((stable_agrees n H).mpr hstable)
    exact ⟨hC,erase_agrees r ▸ hB,⟨A,hA,hone A hshift,h2A⟩,(core_agrees hrn H).mp hcore⟩
  · intro second n r hr hn F hF hI hN hone H hpath hstable
    have hrn : r + 1 ≤ n := Nat.succ_le_of_lt
      ((Nat.le_add_right r r).trans_lt ((two_mul r) ▸ hn))
    have hone' : ∀ A ∈ Audit.A3081s28.shiftFamily 2 1 F, 1 ∈ A := by
      rw [← shift_agrees (Nat.succ_ne_self 1)]
      exact hone
    obtain ⟨hC,hB,_,hcore⟩ := second n r hr hn F hF ((intersect_agrees F).mp hI)
      ((nonstar_agrees n F).mp hN) hone' H ((reach_agrees n F H).mp hpath)
      ((stable_agrees n H).mp hstable)
    exact ⟨hC,(erase_agrees r).symm ▸ hB,(core_agrees hrn H).mpr hcore⟩

end Sub.S3081s28
