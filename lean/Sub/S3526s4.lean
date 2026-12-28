import Mathlib
import Audit.A3526
import Audit.A3526s4

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3526s4

open Audit.A3526 Audit.A3526s4 Finset
open scoped Classical

private theorem prev (A B : Finset ℕ) : shiftLt A B ↔ prec A B := by
  constructor
  · rintro ⟨k,a,b,ne,h⟩
    refine ⟨ne,a.trans b.symm,?_⟩
    intro i hi hj
    have p := h ⟨i,by omega⟩
    rw [orderEmbOfFin_apply,orderEmbOfFin_apply] at p
    exact p
  · rintro ⟨ne,c,p⟩
    refine ⟨B.card,c,rfl,ne,fun i => ?_⟩
    rw [orderEmbOfFin_apply,orderEmbOfFin_apply]
    exact p i.val (by omega) i.isLt

private theorem init {m k : ℕ} (F : Finset (Finset ℕ)) :
    isInitial m k F ↔ (F : Set (Finset ℕ)) ⊆ ksets m k ∧ Initial m k (F : Set (Finset ℕ)) := by
  constructor
  · rintro ⟨s,h⟩
    exact ⟨fun _ a => mem_powersetCard.mp (s a),fun {A B} inc b p =>
      h A B b inc.1 ((prev _ _).mpr p)⟩
  · rintro ⟨s,h⟩
    refine ⟨fun _ a => mem_powersetCard.mpr (s a),fun A B b inc p => ?_⟩
    have q := (prev A B).mp p
    exact h ⟨inc,q.2.1.trans (s b).2⟩ b q

private theorem matchLe (F : Finset (Finset ℕ)) (s : ℕ) :
    matchNum F ≤ s ↔ ¬ MatchingIn F (s + 1) := by
  rw [matchNum,Finset.sup_le_iff]
  constructor
  · rintro h ⟨M,c,sub,dis⟩
    have l := h M (mem_filter.mpr ⟨mem_powerset.mpr sub,dis⟩)
    omega
  · intro no M hm
    obtain ⟨inc,p⟩ := mem_filter.mp hm
    by_contra bad
    obtain ⟨T,t,e⟩ := exists_subset_card_eq (show s + 1 ≤ M.card by omega)
    exact no ⟨T,e,fun A a => (mem_powerset.mp inc) (t a),
      fun A a B b ne => p A (t a) B (t b) ne⟩

theorem solution : Audit.A3526.claim_4 ↔ Audit.A3526s4.claim_1 := by
  constructor
  · intro h m k s hk hs _ F sub ok b
    have finite : F.Finite := by
      have inc : F ⊆ (kSubsets m k : Set (Finset ℕ)) :=
        fun A a => mem_powersetCard.mpr (sub a)
      exact (kSubsets m k).finite_toSet.subset inc
    let T := finite.toFinset
    have eq : (T : Set (Finset ℕ)) = F := finite.coe_toFinset
    have i : isInitial m k T := (init T).mpr (by rw [eq]; exact ⟨sub,ok⟩)
    have c : matchNum T ≤ s := (matchLe _ _).mpr (by rwa [eq])
    rw [← eq]
    exact h m k s hk hs T i c
  · intro h m k s hk hs F i c
    by_cases big : k * (s+1) ≤ m
    · obtain ⟨sub,ok⟩ := (init F).mp i
      exact h m k s hk hs big F sub ok ((matchLe F s).mp c)
    · constructor
      · intro bad
        have inc := (mem_powersetCard.mp (i.1 bad)).1
        have p := inc (mem_image.mpr ⟨k,mem_Icc.mpr ⟨hk,le_rfl⟩,rfl⟩)
        exact big (mem_Icc.mp p).2
      · intro A a
        obtain ⟨inc,card⟩ := mem_powersetCard.mp (i.1 a)
        have u : A ⊆ Icc 1 (k * (s+1) - 1) := by
          intro x hx
          have q := mem_Icc.mp (inc hx)
          exact mem_Icc.mpr ⟨q.1,by omega⟩
        exact ⟨k,hk,le_rfl,by rw [inter_eq_left.mpr u,card]⟩

end Sub.S3526s4
