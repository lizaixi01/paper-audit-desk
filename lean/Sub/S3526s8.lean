import Mathlib
import Audit.A3526
import Audit.A3526s8

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3526s8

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
    G ⊆ Audit.A3526s8.kSets m k ∧ Audit.A3526s8.isInitial G m k := by
  constructor
  · rintro ⟨sub,h⟩
    exact ⟨sub,fun F f H g p => h H F f (mem_powersetCard.mp g).1 ((beforeEq H F).mpr p)⟩
  · rintro ⟨sub,h⟩
    refine ⟨sub,fun H F f inc p => ?_⟩
    exact h F f H (mem_powersetCard.mpr ⟨inc,(equalSize p).trans
      (mem_powersetCard.mp (sub f)).2⟩) ((beforeEq H F).mp p)

private theorem matched (G : Finset (Finset ℕ)) :
    matchNum G = Audit.A3526s8.matchingNum G := by
  unfold matchNum Audit.A3526s8.matchingNum
  apply le_antisymm
  · apply Finset.sup_le
    intro M h
    obtain ⟨sub,dis⟩ := mem_filter.mp h
    have u := mem_powerset.mp sub
    exact Nat.le_findGreatest (card_le_card u) ⟨M,u,dis,rfl⟩
  · apply zeroOr
    rintro i _ ⟨M,sub,dis,rfl⟩
    exact Finset.le_sup (f := card) (b := M) (mem_filter.mpr ⟨mem_powerset.mpr sub,dis⟩)

private theorem idx (k s : ℕ) (F : Finset ℕ) : iIndex k s F = Audit.A3526s8.iOf F s k := by
  unfold iIndex Audit.A3526s8.iOf
  apply le_antisymm
  · apply Finset.sup_le
    intro i h
    obtain ⟨m,v⟩ := mem_filter.mp h
    obtain ⟨l,u⟩ := mem_Ico.mp m
    exact Nat.le_findGreatest u.le ⟨l,u,v⟩
  · apply zeroOr
    rintro i _ ⟨l,u,v⟩
    exact Finset.le_sup (f := id) (b := i) (mem_filter.mpr ⟨mem_Ico.mpr ⟨l,u⟩,v⟩)

private theorem parts (G : Finset (Finset ℕ)) (k s i : ℕ) :
    partGi k s i G = Audit.A3526s8.subfamily G s k i := by
  ext x
  simp only [partGi,Audit.A3526s8.subfamily,mem_filter,idx]

private theorem restricted (G : Finset (Finset ℕ)) (k s : ℕ) :
    resShadow k s G = Audit.A3526s8.restrictedShadow G s k := by
  have tails : ∀ F, tail k s F = Audit.A3526s8.tailOf F s k := by
    intro F
    rw [tail,idx]
    rfl
  ext X
  simp only [resShadow,Audit.A3526.shadow,Audit.A3526s8.restrictedShadow,mem_filter,
    mem_biUnion,mem_powersetCard,tails]
  constructor
  · rintro ⟨⟨A,a,_,c⟩,B,b,sub,inc⟩
    exact ⟨B,b,⟨inc,c⟩,sub⟩
  · rintro ⟨A,a,⟨inc,c⟩,sub⟩
    exact ⟨⟨A,a,inc,c⟩,A,a,sub,inc⟩

theorem solution : Audit.A3526.claim_8 ↔ Audit.A3526s8.claim_1 := by
  constructor
  · intro h m k s pk ps G sub ok b
    have t := h m k s pk ps G ((initial _ _ _).mpr ⟨sub,ok⟩)
      (by rw [matched];exact b)
    simp only [restricted,parts,Nat.cast_mul,ge_iff_le] at t
    exact ⟨fun i l u => t.1 i l (by omega),fun i j a b c d => t.2 i j a (by omega) c (by omega)⟩
  · intro h m k s pk ps G ok b
    obtain ⟨sub,i⟩ := (initial _ _ _).mp ok
    rw [matched] at b
    have t := h m k s pk ps G sub i b
    simp only [restricted,parts,Nat.cast_mul,ge_iff_le]
    exact ⟨fun j l u => t.1 j l (by omega),fun p q a b c d => t.2 p q a (by omega) c (by omega)⟩

end Sub.S3526s8
