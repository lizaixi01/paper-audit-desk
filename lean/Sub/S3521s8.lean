import Mathlib
import Audit.A3521
import Audit.A3521s8

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3521s8

open Audit.A3521 Audit.A3521s8

theorem packSlices {A F : Type} [Field F] (T : A × A × A → F) (m : ℕ) :
    HasSliceDecomp (fun x y z => T (x,y,z)) m ↔ SliceRankLE T m := by
  constructor
  · rintro ⟨s,hs,hsum⟩
    refine ⟨fun i p => s i p.1 p.2.1 p.2.2, fun _ => 1, ?_, ?_⟩
    · intro i
      rcases hs i with ⟨u,v,h⟩ | ⟨u,v,h⟩ | ⟨u,v,h⟩
      · exact Or.inl ⟨u, fun p => v p.1 p.2, h⟩
      · exact Or.inr (Or.inl ⟨u, fun p => v p.1 p.2, h⟩)
      · exact Or.inr (Or.inr ⟨u, fun p => v p.1 p.2, h⟩)
    · intro x y z
      simpa only [one_mul] using hsum x y z
  · rintro ⟨s,c,hs,hsum⟩
    refine ⟨fun i x y z => c i * s i (x,y,z), ?_, hsum⟩
    intro i
    rcases hs i with ⟨u,v,h⟩ | ⟨u,v,h⟩ | ⟨u,v,h⟩
    · left
      exact ⟨fun x => c i * u x, fun y z => v (y,z), fun x y z => by simp only [h, mul_assoc]⟩
    · right; left
      exact ⟨fun y => c i * u y, fun x z => v (x,z), fun x y z => by simp only [h, mul_assoc]⟩
    · right; right
      exact ⟨fun z => c i * u z, fun x y => v (x,y), fun x y z => by simp only [h, mul_assoc]⟩

theorem typeZero : Audit.A3521.claim_8 ↔ Audit.A3521s8.claim_1.{0,0} := by
  constructor
  · intro h A F _ _ T hT
    obtain ⟨existsRep, lower⟩ := h A F (fun x y z => T (x,y,z)) hT
    exact ⟨(packSlices T _).mp existsRep, fun m hm rep =>
      (Nat.not_le.mpr hm) (lower m ((packSlices T m).mpr rep))⟩
  · intro h A _ F _ T hT
    let S : A × A × A → F := fun p => T p.1 p.2.1 p.2.2
    obtain ⟨rep, minimal⟩ := h S hT
    exact ⟨(packSlices S _).mpr rep, fun m hrep =>
      Nat.le_of_not_lt (fun hm => minimal m hm ((packSlices S m).mp hrep))⟩

universe u v w t

theorem mapRank {A : Type u} {B : Type v} {F : Type w} {K : Type t} [Field F] [Field K]
    {T : A × A × A → F} {U : B × B × B → K} {m : ℕ}
    (f : B → A) (e : F →+* K)
    (he : ∀ x y z, U (x,y,z) = e (T (f x, f y, f z))) (h : SliceRankLE T m) :
    SliceRankLE U m := by
  obtain ⟨s,c,h1,h2⟩ := h
  refine ⟨fun i p => e (s i (f p.1, f p.2.1, f p.2.2)), fun i => e (c i), ?_, ?_⟩
  · intro i
    rcases h1 i with ⟨a,b,j⟩ | ⟨a,b,j⟩ | ⟨a,b,j⟩
    · left
      exact ⟨fun x => e (a (f x)), fun p => e (b (f p.1,f p.2)),
        fun x y z => by simp only [j, map_mul]⟩
    · right; left
      exact ⟨fun x => e (a (f x)), fun p => e (b (f p.1,f p.2)),
        fun x y z => by simp only [j, map_mul]⟩
    · right; right
      exact ⟨fun x => e (a (f x)), fun p => e (b (f p.1,f p.2)),
        fun x y z => by simp only [j, map_mul]⟩
  · intro x y z
    simp only [he, h2, map_sum, map_mul]

theorem countableCase (h : Audit.A3521s8.claim_1.{w,t})
    {A : Type u} {F : Type v} [Fintype A] [Field F] [Countable F]
    (T : A × A × A → F) (diag : ∀ x y z, T (x,y,z) ≠ 0 ↔ x = y ∧ y = z) :
    SliceRankEq T (Fintype.card A) := by
  let e : Shrink.{w} A ≃ A := (equivShrink.{w} A).symm
  let r : Shrink.{t} F ≃+* F := Shrink.ringEquiv.{t} F
  let _ : Fintype (Shrink.{w} A) := Fintype.ofEquiv A e.symm
  let U : Shrink.{w} A × Shrink.{w} A × Shrink.{w} A → Shrink.{t} F :=
    fun p => r.symm (T (e p.1,e p.2.1,e p.2.2))
  have key : SliceRankEq U (Fintype.card (Shrink.{w} A)) := h U (by
    intro x y z
    simp [U,diag])
  rw [Fintype.card_congr e] at key
  refine ⟨mapRank e.symm r.toRingHom ?_ key.1,?_⟩
  · intro x y z
    simp [U]
  · intro m hm hT
    exact key.2 m hm (mapRank e r.symm.toRingHom (fun _ _ _ => rfl) hT)

theorem smallClosure {F : Type v} [Field F] {S : Set F} (hs : S.Countable) :
    Countable (Subfield.closure S) :=
  Cardinal.mk_le_aleph0_iff.mp ((Subfield.cardinalMk_closure_le_max S).trans
    (max_le hs.le_aleph0 le_rfl))

theorem supportSlice {A : Type u} {F : Type v} [Fintype A] [Field F]
    {s : A × A × A → F} (h : IsSlice s) :
    ∃ S : Set F, S.Countable ∧ ∀ K : Subfield F, S ⊆ K →
      ∃ f : A × A × A → K, IsSlice f ∧ ∀ p, K.subtype (f p) = s p := by
  rcases h with ⟨a,b,j⟩ | ⟨a,b,j⟩ | ⟨a,b,j⟩
  · refine ⟨Set.range a ∪ Set.range b, (Set.countable_range a).union (Set.countable_range b), ?_⟩
    intro K hs
    let g : A → K := fun x => ⟨a x, hs (Or.inl ⟨x,rfl⟩)⟩
    let q : A × A → K := fun p => ⟨b p, hs (Or.inr ⟨p,rfl⟩)⟩
    refine ⟨fun p => g p.1 * q (p.2.1,p.2.2), ?_, ?_⟩
    · exact Or.inl ⟨g, q, fun _ _ _ => rfl⟩
    · rintro ⟨x,y,z⟩
      exact (j x y z).symm
  · refine ⟨Set.range a ∪ Set.range b, (Set.countable_range a).union (Set.countable_range b), ?_⟩
    intro K hs
    let g : A → K := fun x => ⟨a x, hs (Or.inl ⟨x,rfl⟩)⟩
    let q : A × A → K := fun p => ⟨b p, hs (Or.inr ⟨p,rfl⟩)⟩
    refine ⟨fun p => g p.2.1 * q (p.1,p.2.2), ?_, ?_⟩
    · exact Or.inr (Or.inl ⟨g, q, fun _ _ _ => rfl⟩)
    · rintro ⟨x,y,z⟩
      exact (j x y z).symm
  · refine ⟨Set.range a ∪ Set.range b, (Set.countable_range a).union (Set.countable_range b), ?_⟩
    intro K hs
    let g : A → K := fun x => ⟨a x, hs (Or.inl ⟨x,rfl⟩)⟩
    let q : A × A → K := fun p => ⟨b p, hs (Or.inr ⟨p,rfl⟩)⟩
    refine ⟨fun p => g p.2.2 * q (p.1,p.2.1), ?_, ?_⟩
    · exact Or.inr (Or.inr ⟨g, q, fun _ _ _ => rfl⟩)
    · rintro ⟨x,y,z⟩
      exact (j x y z).symm

theorem resizeRank (h : Audit.A3521s8.claim_1.{w,t}) : Audit.A3521s8.claim_1.{u,v} := by
  classical
  intro A F _ _ T diag
  constructor
  · let K := Subfield.closure (Set.range T)
    let _ : Countable K := smallClosure (Set.countable_range T)
    let U : A × A × A → K := fun p => ⟨T p,Subfield.subset_closure ⟨p,rfl⟩⟩
    have hd : ∀ x y z, U (x,y,z) ≠ 0 ↔ x = y ∧ y = z := by
      intro x y z
      exact (not_congr (show U (x,y,z) = 0 ↔ T (x,y,z) = 0 from
        ⟨fun he => congrArg K.subtype he, fun he => Subtype.ext he⟩)).trans (diag x y z)
    exact mapRank id K.subtype (fun _ _ _ => rfl) (countableCase h U hd).1
  · intro m hm rep
    obtain ⟨s,c,hs,he⟩ := rep
    choose S hS liftS using fun i => supportSlice (hs i)
    let H : Set F := Set.range c ∪ ⋃ i, S i
    have hH : H.Countable := (Set.countable_range c).union (Set.countable_iUnion hS)
    let K := Subfield.closure H
    let _ : Countable K := smallClosure hH
    have hsK (i : Fin m) : S i ⊆ K := by
      intro x hx
      exact Subfield.subset_closure (Or.inr (Set.mem_iUnion.mpr ⟨i,hx⟩))
    choose s' hs' he' using fun i => liftS i K (hsK i)
    let c' : Fin m → K := fun i => ⟨c i,Subfield.subset_closure (Or.inl ⟨i,rfl⟩)⟩
    let U : A × A × A → K := fun p => ∑ i, c' i * s' i p
    have hu : SliceRankLE U m := ⟨s', c', hs', fun _ _ _ => rfl⟩
    have heq (x y z : A) : K.subtype (U (x,y,z)) = T (x,y,z) := by
      have coeff (i : Fin m) : K.subtype (c' i) = c i := rfl
      simp only [U, map_sum, map_mul, coeff, he', he]
    have hd : ∀ x y z, U (x,y,z) ≠ 0 ↔ x = y ∧ y = z := by
      intro x y z
      rw [← diag x y z, ← heq, map_ne_zero_iff _ (RingHom.injective K.subtype)]
    exact (countableCase h U hd).2 m hm hu

theorem solution : Audit.A3521.claim_8 ↔ Audit.A3521s8.claim_1.{u,v} :=
  ⟨fun h => resizeRank (typeZero.mp h), fun h => typeZero.mpr (resizeRank h)⟩

end Sub.S3521s8
