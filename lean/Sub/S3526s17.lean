import Mathlib
import Audit.A3526
import Audit.A3526s17

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3526s17

open Audit.A3526 Audit.A3526s17 Finset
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
    fracMatchNum n (fam n T) = nuStar n T := by
  unfold fracMatchNum nuStar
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

private theorem degree {n : ℕ} (T : Finset (Finset (Fin n))) (d : ℕ) :
    minDeg n d (fam n T) = deltaD n d T := by
  unfold minDeg deltaD
  simp only [pieces]
  split
  next h =>
    rw [dif_pos (image_nonempty.mpr (map_nonempty.mp h)),min'_eq_inf',inf'_image,inf'_map]
    apply inf'_congr _ rfl
    intro S _
    change ((T.map (part n)).filter (fun A => part n S ⊆ A)).card =
      (T.filter (fun A => S ⊆ A)).card
    rw [filter_map,card_map]
    apply congrArg Finset.card
    ext y
    simp only [mem_filter,Function.comp_apply,inc]
  next h =>
    rw [dif_neg (fun a => h (map_nonempty.mpr (image_nonempty.mp a)))]

private theorem families (n k s : ℕ) :
    (@Finset.filter _ (fun F => fracMatchNum n F < (s:ℝ) + 1) (Classical.decPred _)
      (kSubsets n k).powerset) =
    (univ.filter (fun T : Finset (Finset (Fin n)) =>
        (∀ A ∈ T, A.card = k) ∧ nuStar n T < (s:ℝ) + 1)).map (fam n) := by
  ext F
  rw [mem_filter,mem_powerset,pieces,subset_map_iff,mem_map]
  constructor
  · rintro ⟨⟨T,sub,rfl⟩,lt⟩
    refine ⟨T,mem_filter.mpr ⟨mem_univ _,?_,?_⟩,rfl⟩
    · exact fun A m => (mem_powersetCard.mp (sub m)).2
    · rw [← value T]
      exact lt
  · rintro ⟨T,h,rfl⟩
    obtain ⟨_,ok,lt⟩ := mem_filter.mp h
    refine ⟨⟨T,?_,rfl⟩,by rwa [value]⟩
    exact fun A m => mem_powersetCard.mpr ⟨subset_univ _,ok A m⟩

private theorem maxVals {α : Type} (T : Finset α) (f : α → ℕ) :
    (if h : (T.image f).Nonempty then (T.image f).max' h else 0) = T.sup f := by
  split
  next h =>
    rw [max'_eq_sup',sup'_eq_sup,sup_image]
    rfl
  next h =>
    have e : T = ∅ := not_nonempty_iff_eq_empty.mp (fun ht => h (image_nonempty.mpr ht))
    simp [e]

private theorem sizeM (n k s : ℕ) : emcFracMax n k s = mStar n k s := by
  unfold emcFracMax emcFracMaxR mStar
  rw [families,sup_map]
  dsimp only
  rw [maxVals]
  apply sup_congr rfl
  intro T _
  exact card_map _

private theorem sizeD (n k d s : ℕ) : diracFracMax n k d s = mDStar n k s d := by
  unfold diracFracMax diracFracMaxR mDStar
  rw [families,sup_map]
  dsimp only
  rw [maxVals]
  exact sup_congr rfl fun T _ => degree T d

theorem solution : Audit.A3526.claim_17 ↔ Audit.A3526s17.claim_1 := by
  constructor
  · intro h n k s d _ pk ps nk dk
    rw [← sizeD,← sizeM]
    exact h n k d s pk ps (by omega) nk
  · intro h n k d s pk ps dk nk
    rw [sizeD,sizeM]
    have pos : 0 < k * (s+1) := Nat.mul_pos pk (Nat.succ_pos _)
    exact h n k s d (pos.trans_le nk) pk ps nk (by omega)

end Sub.S3526s17
