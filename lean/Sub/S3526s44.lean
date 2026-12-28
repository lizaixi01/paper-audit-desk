import Mathlib
import Audit.A3526
import Audit.A3526s44

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3526s44

open Audit.A3526 Audit.A3526s44 Finset
open scoped Classical

private def shift (n : ℕ) : Fin n ↪ ℕ where
  toFun i := i.val + 1
  inj' := by intro i j e; exact Fin.ext (Nat.succ.inj e)

private theorem ground (n : ℕ) : Icc 1 n = (univ.map (shift n)) := by
  ext i
  rw [mem_Icc,mem_map]
  constructor
  · rintro ⟨l,h⟩
    exact ⟨⟨i-1,by omega⟩,mem_univ _,Nat.sub_add_cancel l⟩
  · rintro ⟨v,_,rfl⟩
    exact ⟨Nat.succ_pos _,v.isLt⟩

private def part (n : ℕ) : Finset (Fin n) ↪ Finset ℕ :=
  (mapEmbedding (shift n)).toEmbedding

private def fam (n : ℕ) : Finset (Finset (Fin n)) ↪ Finset (Finset ℕ) :=
  (mapEmbedding (part n)).toEmbedding

private theorem pieces (n k : ℕ) :
    kSubsets n k = (univ.powersetCard k).map (part n) := by
  rw [kSubsets,ground,powersetCard_map]
  rfl

private theorem inside {n : ℕ} (A : Finset (Fin n)) (i : Fin n) :
    shift n i ∈ part n A ↔ i ∈ A :=
  mem_map' _

private theorem inc {n : ℕ} (A B : Finset (Fin n)) :
    part n A ⊆ part n B ↔ A ⊆ B :=
  map_subset_map

private theorem choose {n : ℕ} (T : Finset (Finset (Fin n))) (i : Fin n) :
    (fam n T).filter (fun A => shift n i ∈ A) = (T.filter (fun A => i ∈ A)).map (part n) := by
  change (T.map (part n)).filter _ = _
  rw [filter_map]
  congr 1
  ext x
  simp only [mem_filter,Function.comp_apply,inside]

private theorem value {n : ℕ} (T : Finset (Finset (Fin n))) :
    fracMatchNum n (fam n T) = fractionalMatchingNumber T := by
  unfold fracMatchNum fractionalMatchingNumber
  apply congrArg sSup
  ext z
  constructor
  · rintro ⟨w,⟨box,_,lim⟩,eq⟩
    refine ⟨fun A => w (part n A), ?_, ?_, ?_⟩
    · exact fun A h => box _ (mem_map.mpr ⟨A,h,rfl⟩)
    · intro i
      have l := lim (shift n i) (by rw [ground]; exact mem_map.mpr ⟨i,mem_univ _,rfl⟩)
      rwa [choose,sum_map] at l
    · change z = ∑ A ∈ T.map (part n), w A at eq
      rwa [sum_map] at eq
  · rintro ⟨w,box,lim,eq⟩
    let W : Finset ℕ → ℝ := Function.extend (part n)
      (fun A => if A ∈ T then w A else 0) (fun _ => 0)
    have same (A) (h : A ∈ T) : W (part n A) = w A := by
      simp [W,(part n).injective.extend_apply,h]
    refine ⟨W,⟨?_,?_,?_⟩,?_⟩
    · intro B h
      obtain ⟨A,m,rfl⟩ := mem_map.mp (show B ∈ T.map (part n) from h)
      rw [same A m]
      exact box A m
    · intro B h
      by_cases pre : ∃ A, part n A = B
      · obtain ⟨A,rfl⟩ := pre
        have m : A ∉ T := fun t => h (mem_map.mpr ⟨A,t,rfl⟩)
        simp [W,(part n).injective.extend_apply,m]
      · simp [W,Function.extend,pre]
    · rw [ground]
      intro i h
      obtain ⟨j,_,rfl⟩ := mem_map.mp h
      rw [choose,sum_map]
      refine le_trans (le_of_eq ?_) (lim j)
      exact sum_congr rfl fun A ha => same A (mem_filter.mp ha).1
    · change z = ∑ A ∈ T.map (part n), W A
      rw [sum_map,eq]
      exact sum_congr rfl fun A ha => (same A ha).symm

private theorem matchSup (F : Finset (Finset ℕ)) :
    matchNum F = sSup {r : ℕ | ∃ M : Finset (Finset ℕ), M ⊆ F ∧
      (∀ A ∈ M, ∀ B ∈ M, A ≠ B → Disjoint A B) ∧ M.card = r} := by
  let C := {r : ℕ | ∃ M : Finset (Finset ℕ), M ⊆ F ∧
      (∀ A ∈ M, ∀ B ∈ M, A ≠ B → Disjoint A B) ∧ M.card = r}
  have bd : BddAbove C := by
    refine ⟨F.card,?_⟩
    rintro _ ⟨M,sub,_,rfl⟩
    exact card_le_card sub
  have ne : C.Nonempty := ⟨0,∅,empty_subset _,by simp, rfl⟩
  apply le_antisymm
  · apply Finset.sup_le
    intro M h
    obtain ⟨sub,dis⟩ := mem_filter.mp h
    exact le_csSup bd ⟨M,mem_powerset.mp sub,dis,rfl⟩
  · apply csSup_le ne
    rintro k ⟨M,sub,dis,rfl⟩
    exact Finset.le_sup (f := card) (b := M) (mem_filter.mpr ⟨mem_powerset.mpr sub,dis⟩)

private theorem matchMap {n : ℕ} (T : Finset (Finset (Fin n))) :
    matchNum (fam n T) = sSup {r : ℕ | ∃ M : Finset (Finset (Fin n)), M ⊆ T ∧
      (∀ A ∈ M, ∀ B ∈ M, A ≠ B → Disjoint A B) ∧ M.card = r} := by
  rw [matchSup]
  apply congrArg sSup
  ext r
  constructor
  · rintro ⟨M,h,dis,c⟩
    obtain ⟨U,sub,rfl⟩ := subset_map_iff.mp (show M ⊆ T.map (part n) from h)
    rw [card_map] at c
    refine ⟨U,sub,?_,c⟩
    intro A a B b ne
    exact (disjoint_map (shift n)).mp (dis _ ((mem_map' (part n)).mpr a)
      _ ((mem_map' (part n)).mpr b) ((part n).injective.ne ne))
  · rintro ⟨M,h,dis,c⟩
    refine ⟨M.map (part n),map_subset_map.mpr h,?_,by rwa [card_map]⟩
    intro A a B b ne
    obtain ⟨X,x,rfl⟩ := mem_map.mp a
    obtain ⟨Y,y,rfl⟩ := mem_map.mp b
    exact (disjoint_map (shift n)).mpr (dis X x Y y (fun e => ne (congrArg _ e)))

private theorem whole {n : ℕ} (T : Finset (Finset (Fin n))) :
    matchNum (fam n T) = matchingNumber T := matchMap T

private theorem emptySets {n : ℕ} (F : Finset (Finset (Fin n))) (h : ∀ A ∈ F, A.card = 0) :
    (matchingNumber F : ℝ) ≤ fractionalMatchingNumber F := by
  have p : matchNum (fam n F) ≤ F.card := by
    apply Finset.sup_le
    intro U u
    exact (card_le_card (mem_powerset.mp (mem_filter.mp u).1)).trans_eq (card_map _)
  rw [← whole]
  apply le_trans (b := (F.card : ℝ)) (by exact_mod_cast p)
  unfold fractionalMatchingNumber
  apply le_csSup
  · refine ⟨(F.card : ℝ),?_⟩
    rintro _ ⟨w,b,_,rfl⟩
    have e := Finset.sum_le_sum (s := F) (fun A a => (b A a).2)
    simpa using e
  · refine ⟨fun _ => 1,by simp,?_,by simp⟩
    intro i
    have z : F.filter (fun A => i ∈ A) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro A hh
      obtain ⟨a,b⟩ := mem_filter.mp hh
      exact notMem_empty _ ((card_eq_zero.mp (h A a)) ▸ b)
    simp [z]

theorem solution : Audit.A3526.claim_44 ↔ Audit.A3526s44.claim_1 := by
  constructor
  · intro h n k T sub
    rcases Nat.eq_zero_or_pos k with rfl|p
    · exact emptySets T sub
    · rw [← whole,← value]
      refine h n k p _ ?_
      rw [pieces]
      exact map_subset_map.mpr (fun A a => mem_powersetCard.mpr ⟨subset_univ _,sub A a⟩)
  · intro h n k _ F sub
    rw [pieces,subset_map_iff] at sub
    obtain ⟨T,inc,rfl⟩ := sub
    have ok := h n k T (fun A a => (mem_powersetCard.mp (inc a)).2)
    rw [← whole,← value] at ok
    exact ok

end Sub.S3526s44
