import Mathlib
import Audit.A3526
import Audit.A3526s9

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3526s9

open Audit.A3526 Finset
open scoped Classical

private theorem beforeEq (A B : Finset ℕ) :
    shiftLt A B ↔ A ≠ B ∧ List.Forall₂ (· ≤ ·) (A.sort (· ≤ ·)) (B.sort (· ≤ ·)) := by
  rw [List.forall₂_iff_get]
  constructor
  · rintro ⟨k,a,b,ne,ok⟩
    refine ⟨ne, by simp [a,b], ?_⟩
    intro i hi hj
    have p := ok ⟨i,by simpa [a] using hi⟩
    rw [orderEmbOfFin_apply,orderEmbOfFin_apply] at p
    exact p
  · rintro ⟨ne,c,r⟩
    rw [length_sort,length_sort] at c
    refine ⟨B.card,c,rfl,ne,fun i => ?_⟩
    rw [orderEmbOfFin_apply,orderEmbOfFin_apply]
    exact r i.val (by simpa [c] using i.isLt) (by simpa using i.isLt)

private theorem equalSize {A B : Finset ℕ} (p : shiftLt A B) : A.card = B.card := by
  obtain ⟨_,a,b,_⟩ := p
  exact a.trans b.symm

private theorem zeroOr {P : ℕ → Prop} [DecidablePred P] {k x : ℕ}
    (h : ∀ i, i ≤ k → P i → i ≤ x) : Nat.findGreatest P k ≤ x := by
  by_cases p : Nat.findGreatest P k = 0
  · exact p.le.trans (Nat.zero_le _)
  exact h _ (Nat.findGreatest_le _) (Nat.findGreatest_of_ne_zero rfl p)

private theorem initial (m k : ℕ) (G : Finset (Finset ℕ)) :
    Audit.A3526.isInitial m k G ↔
    G ⊆ Audit.A3526s9.kSets m k ∧ Audit.A3526s9.isInitial m k G := by
  constructor
  · rintro ⟨sub,h⟩
    exact ⟨sub,fun H g F f p => h H F f (mem_powersetCard.mp g).1 ((beforeEq H F).mpr p.2)⟩
  · rintro ⟨sub,h⟩
    refine ⟨sub,fun H F f inc p => ?_⟩
    exact h H (mem_powersetCard.mpr ⟨inc,(equalSize p).trans
      (mem_powersetCard.mp (sub f)).2⟩) F f ⟨equalSize p,(beforeEq H F).mp p⟩

private theorem matched (G : Finset (Finset ℕ)) (s : ℕ) :
    matchNum G ≤ s ↔ Audit.A3526s9.matchingLe G s := by
  rw [matchNum,Finset.sup_le_iff]
  exact ⟨fun h M sub dis => h M (mem_filter.mpr ⟨mem_powerset.mpr sub,dis⟩),
    fun h M m => h M (mem_powerset.mp (mem_filter.mp m).1) (mem_filter.mp m).2⟩

private theorem idx (k s : ℕ) (F : Finset ℕ) : iIndex k s F = Audit.A3526s9.iOf s k F := by
  unfold iIndex Audit.A3526s9.iOf
  apply le_antisymm
  · apply Finset.sup_le
    intro i h
    obtain ⟨m,v⟩ := mem_filter.mp h
    obtain ⟨l,u⟩ := mem_Ico.mp m
    exact Nat.le_findGreatest (by change i ≤ k-1;omega) v
  · apply zeroOr
    intro i u v
    rcases Nat.eq_zero_or_pos i with rfl|l
    · exact Nat.zero_le _
    · exact Finset.le_sup (f := id) (b := i) (mem_filter.mpr ⟨mem_Ico.mpr ⟨l,by omega⟩,v⟩)

private theorem sh {m k : ℕ} (G : Finset (Finset ℕ)) (sub : G ⊆ Audit.A3526s9.kSets m k) :
    Audit.A3526.shadow k G = Audit.A3526s9.shadowFam m k G := by
  ext B
  rw [Audit.A3526.shadow,Audit.A3526s9.shadowFam,mem_biUnion,mem_filter]
  constructor
  · rintro ⟨F,f,h⟩
    obtain ⟨q,c⟩ := mem_powersetCard.mp h
    exact ⟨mem_powersetCard.mpr ⟨q.trans (mem_powersetCard.mp (sub f)).1,c⟩,F,f,q⟩
  · rintro ⟨h,F,f,q⟩
    exact ⟨F,f,mem_powersetCard.mpr ⟨q,(mem_powersetCard.mp h).2⟩⟩

private theorem restricted {m k : ℕ} (s : ℕ) (G : Finset (Finset ℕ))
    (sub : G ⊆ Audit.A3526s9.kSets m k) (T : Finset ℕ) :
    resShadow k s (partGPlusT k s G T) =
      Audit.A3526s9.resShadow m k s (Audit.A3526s9.gPlus s k G T) := by
  have tails : ∀ F, tail k s F = Audit.A3526s9.tailOf s k F := by
    intro F
    rw [tail,idx]
    rfl
  have parts : partGPlusT k s G T = Audit.A3526s9.gPlus s k G T := by
    ext x
    simp only [partGPlusT,Audit.A3526s9.gPlus,mem_filter,tails]
  have inc : partGPlusT k s G T ⊆ Audit.A3526s9.kSets m k :=
    fun _ h => sub (mem_filter.mp h).1
  rw [resShadow,sh _ inc,parts,Audit.A3526s9.resShadow]
  ext X
  simp only [mem_filter,tails]

theorem solution : Audit.A3526.claim_9 ↔ Audit.A3526s9.claim_1 := by
  constructor
  · intro h m k s G T U _ pk ps sub ok b a c d
    rw [← restricted s G sub, ← restricted s G sub,← Finset.disjoint_iff_inter_eq_empty]
    exact h _ _ _ pk ps G ((initial _ _ _).mpr ⟨sub,ok⟩)
      (by rw [matched,sh _ sub];exact b) _ _ a c d
  · intro h m k s pk ps G ok b T U a c d
    have pm : 0 < m := by
      by_contra h0
      have z : Icc 1 m = ∅ := Icc_eq_empty_of_lt (by omega)
      rw [z] at a c
      exact d ((subset_empty.mp a).trans (subset_empty.mp c).symm)
    obtain ⟨sub,i⟩ := (initial _ _ _).mp ok
    rw [matched,sh _ sub] at b
    rw [restricted s G sub, restricted s G sub,Finset.disjoint_iff_inter_eq_empty]
    exact h m k s G T U pm pk ps sub i b a c d

end Sub.S3526s9
