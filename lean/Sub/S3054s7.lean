import Mathlib
import Audit.A3054
import Audit.A3054s7

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3054s7

open Audit.A3054
open Audit.A3054s7 (TournamentAlpha TournamentFree HasErdosHajnalProperty ObtainedBySubstitution)
open Classical
variable {V W A B : Type} {m n l : ℕ}

private def pullT (e : V ≃ W) (R : W → W → Prop) (i j : V) := R (e i) (e j)

private theorem pullTour (e : V ≃ W) {R : W → W → Prop}
    (ht : IsTournament R) : IsTournament (pullT e R) :=
  ⟨fun i => ht.1 _,fun i j hij => ht.2 (e i) (e j) (fun h => hij (e.injective h))⟩

private theorem transImage (e : V ↪ W) {T : V → V → Prop} {R : W → W → Prop}
    (h : ∀ i j, T i j ↔ R (e i) (e j)) {X : Finset V} (hX : IsTransitiveOn T X) :
    IsTransitiveOn R (X.map e) := by
  intro a ha b hb c hc
  obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp ha
  obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hb
  obtain ⟨k,hk,rfl⟩ := Finset.mem_map.mp hc
  rw [← h, ← h, ← h]
  exact hX i hi j hj k hk

-- A finset maximum and a supremum of attained sizes give exactly the same bound.
private theorem alpha [Fintype V] (e : Fin m ≃ V) (R : V → V → Prop) :
    transNum (pullT e R) = TournamentAlpha V R := by
  let T := pullT e R
  let good := {n : ℕ | ∃ X : Finset V, IsTransitiveOn R X ∧ X.card = n}
  change transNum T = sSup good
  have hb : BddAbove good := by
    refine ⟨Fintype.card V, ?_⟩
    rintro k ⟨X,_,rfl⟩
    exact Finset.card_le_univ X
  have hn : good.Nonempty := ⟨0, ∅, by simp [IsTransitiveOn], rfl⟩
  unfold transNum
  apply le_antisymm
  · apply Finset.sup_le
    intro X hx
    by_cases h : IsTransitiveOn T X
    · rw [if_pos h]
      exact le_csSup hb ⟨_,transImage e.toEmbedding (fun x y => Iff.rfl) h,Finset.card_map _⟩
    · rw [if_neg h]
      exact Nat.zero_le _
  · apply csSup_le hn
    rintro k ⟨X,hX,rfl⟩
    have h : IsTransitiveOn T (X.map e.symm.toEmbedding) :=
      transImage _ (by simp [T,pullT]) hX
    have hh := Finset.le_sup (f := fun Y => if IsTransitiveOn T Y then Y.card else 0)
      (Finset.mem_univ (X.map e.symm.toEmbedding))
    simpa only [if_pos h,Finset.card_map] using hh
private theorem eh (e : Fin m ≃ V) (S : V → V → Prop) :
    HasErdosHajnalProperty V S ↔ HasEHTourn (pullT e S) := by
  constructor
  · rintro ⟨δ,hpos,h⟩
    refine ⟨δ,hpos,?_⟩
    intro n T ht hf
    have hfree : TournamentFree V S (Fin n) T := by
      intro f hi hsub
      exact hf ⟨e.toEmbedding.trans ⟨f,hi⟩,fun i j => (hsub (e i) (e j)).symm⟩
    have ha : transNum T = TournamentAlpha (Fin n) T := alpha (Equiv.refl _) T
    rw [ha]
    simpa only [Fintype.card_fin] using h (Fin n) T ht hfree
  · rintro ⟨δ,hpos,h⟩
    refine ⟨δ,hpos,?_⟩
    intro W inst T ht hf
    let d := (Fintype.equivFin W).symm
    have hfree : IsTournFree (pullT d T) (pullT e S) := by
      rintro ⟨g,hg⟩
      apply hf (fun i => d (g (e.symm i)))
        (d.injective.comp (g.injective.comp e.symm.injective))
      intro i j
      simpa only [pullT,Equiv.apply_symm_apply] using (hg (e.symm i) (e.symm j)).symm
    rw [← alpha d]
    exact h _ _ (pullTour d ht) hfree

private theorem subRule (L : A → A → Prop) (R : B → B → Prop) (S : V → V → Prop) :
    ObtainedBySubstitution A L B R V S ↔
      ∃ (v : A) (e : V ≃ ({a : A // a ≠ v} ⊕ B)), ∀ i j, S i j ↔ tournSubst L R v (e i) (e j) := by
  constructor
  · rintro ⟨v,e,hll,hrr,hlr,hrl⟩
    refine ⟨v,e,?_⟩
    intro i j
    cases hi : e i <;> cases hj : e j
    · exact hll _ _ i j hi hj
    · exact hlr _ _ i j hi hj
    · exact hrl _ _ i j hi hj
    · exact hrr _ _ i j hi hj
  · rintro ⟨v,e,h⟩
    refine ⟨v,e,?_,?_,?_,?_⟩ <;> intro a b i j hi hj <;>
      rw [h i j, hi, hj] <;> exact Iff.rfl
private theorem relabel (e : Fin m ≃ A) (f : Fin n ≃ B) (g : Fin l ≃ V)
    (L : A → A → Prop) (R : B → B → Prop) (S : V → V → Prop)
    (hm : 2 ≤ m) (hn : 2 ≤ n) (hs : ObtainedBySubstitution A L B R V S) :
    IsTournSubst (pullT e L) (pullT f R) (pullT g S) := by
  obtain ⟨v,t,ht⟩ := (subRule L R S).mp hs
  let u : {a : A // a ≠ v} ≃ {i : Fin m // i ≠ e.symm v} :=
    e.symm.subtypeEquiv (fun a => by simp)
  let z := Equiv.sumCongr u f.symm
  have hz (a b : {x : A // x ≠ v} ⊕ B) :
      tournSubst L R v a b ↔
        tournSubst (pullT e L) (pullT f R) (e.symm v) (z a) (z b) := by
    cases a <;> cases b <;> simp [tournSubst,z,u,pullT,Equiv.subtypeEquiv]
  exact ⟨hm,hn,e.symm v,g.trans (t.trans z),fun i j => (ht (g i) (g j)).trans (hz _ _)⟩
theorem solution : Audit.A3054.claim_7 ↔ Audit.A3054s7.claim_1 := by
  constructor
  · intro h A B V _ _ _ L R S hl hr hs hm hn hL hR hsub
    let e := (Fintype.equivFin A).symm
    let f := (Fintype.equivFin B).symm
    let g := (Fintype.equivFin V).symm
    exact (eh g S).mpr (h _ _ _ _ _ _ (pullTour e hl) (pullTour f hr) (pullTour g hs)
      ((eh e L).mp hL) ((eh f R).mp hR) (relabel e f g L R S hm hn hsub))
  · rintro h m n l L R S hl hr hs hL hR ⟨hm,hn,hsub⟩
    refine (eh (Equiv.refl _) S).mp (h (Fin m) (Fin n) (Fin l) L R S hl hr hs ?_ ?_
      ((eh (Equiv.refl _) L).mpr hL) ((eh (Equiv.refl _) R).mpr hR)
      ((subRule L R S).mpr hsub))
    · simpa using hm
    · simpa using hn

end Sub.S3054s7
