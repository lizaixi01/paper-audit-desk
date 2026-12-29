import Mathlib
import Audit.A2948
import Audit.A2948s5

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2948s5

open Audit.A2948
universe u v

private theorem layers {G : Type*} [Group G] [DecidableEq G] (S : Finset G)
    (n : ℕ) (x : G) :
    x ∈ wordBallNat S n ↔
    ∃ l : List G, (∀ g ∈ l, g ∈ S) ∧ l.length ≤ n ∧ l.prod = x := by
  induction n generalizing x with
  | zero =>
    simp [wordBallNat, eq_comm]
  | succ n ih =>
    rw [wordBallNat, Finset.mem_union, Finset.mem_biUnion]
    constructor
    · rintro (h | ⟨z,hz,h⟩)
      · obtain ⟨l,hl,le,rfl⟩ := (ih x).mp h
        exact ⟨l,hl,Nat.le_succ_of_le le,rfl⟩
      · obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp h
        obtain ⟨l,hl,le,rfl⟩ := (ih z).mp hz
        refine ⟨l ++ [a], ?_, by simpa using le, by simp⟩
        intro g hg
        simp only [List.mem_append, List.mem_singleton] at hg
        rcases hg with hg | rfl
        · exact hl g hg
        · exact ha
    · rintro ⟨l,hl,le,rfl⟩
      induction l using List.reverseRecOn with
      | nil => exact .inl ((ih _).mpr ⟨[], by simp⟩)
      | append_singleton l a _ =>
        right
        have p : l.prod ∈ wordBallNat S n :=
          (ih _).mpr ⟨l,fun g hg => hl g (List.mem_append_left _ hg),by simpa using le,rfl⟩
        exact ⟨l.prod, p, Finset.mem_image.mpr ⟨a,hl a (by simp),by simp⟩⟩

private theorem ball {G : Type*} [Group G] [DecidableEq G] (S : Finset G)
    (R : ℝ) (hR : 1 < R) :
    (wordBall S R : Set G) = Audit.A2948s5.wordBall S R := by
  have nn : 0 ≤ R := by linarith
  ext x
  simp only [wordBall, if_pos nn, Finset.mem_coe, layers, Nat.le_floor_iff nn,
    Audit.A2948s5.wordBall, Set.mem_setOf_eq]

private theorem enumerable {G : Type*} [Group G] (S : Finset G)
    (h : Audit.A2948s5.generatingSet S) : Countable G := by
  let f : FreeGroup S →* G := FreeGroup.lift (fun a : S => a.1)
  have full : f.range = ⊤ := by
    apply top_unique
    rw [← h.2.2]
    rw [Subgroup.closure_le]
    exact fun a ha => ⟨FreeGroup.of ⟨a,ha⟩, FreeGroup.lift_apply_of⟩
  exact (MonoidHom.range_eq_top.mp full).countable

private theorem generation {G : Type u} {K : Type v} [Group G] [Group K]
    (S : Finset G) (h : Audit.A2948s5.generatingSet S) (e : G ≃* K) :
    Audit.A2948s5.generatingSet (S.map e.toEquiv.toEmbedding) := by
  refine ⟨Finset.map_nonempty.mpr h.1, ?_, ?_⟩
  · intro x hx
    rw [Finset.mem_map_equiv] at hx ⊢
    change e.symm (x⁻¹) ∈ S
    rw [map_inv]
    exact h.2.1 _ hx
  · rw [Finset.coe_map]
    change Subgroup.closure (e.toMonoidHom '' (S : Set G)) = ⊤
    rw [← MonoidHom.map_closure, h.2.2]
    exact Subgroup.map_top_of_surjective e.toMonoidHom e.surjective

private theorem transport {G : Type u} {K : Type v} [Group G] [Group K]
    (S : Finset G) (e : G ≃* K) (R : ℝ) :
    e '' Audit.A2948s5.wordBall S R =
      Audit.A2948s5.wordBall (S.map e.toEquiv.toEmbedding) R := by
  ext y
  constructor
  · rintro ⟨x,⟨l,hl,le,hx⟩,rfl⟩
    refine ⟨l.map e, ?_, by simpa using le, (List.prod_hom l e).trans (congrArg e hx)⟩
    intro z hz
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hz
    exact Finset.mem_map.mpr ⟨a, hl a ha, rfl⟩
  · rintro ⟨l,hl,le,rfl⟩
    refine ⟨e.symm l.prod, ⟨l.map e.symm,?_,by simpa using le,List.prod_hom l e.symm⟩,
      e.apply_symm_apply _⟩
    intro z hz
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hz
    exact Finset.mem_map_equiv.mp (hl b hb)

-- The recursive ball and list ball agree without changing the group.
-- When changing the universe we use countability from finite generation.
private theorem changeUniverse (p : Audit.A2948s5.claim_1.{v}) :
    Audit.A2948s5.claim_1.{u} := by
  intro G _ S R d hd hd' hR hs bound
  haveI : Countable G := enumerable S hs
  let e : G ≃* Shrink.{v} G := Shrink.mulEquiv.symm
  have same := transport S e R
  obtain ⟨all,fin,size⟩ := p _ (S.map e.toEquiv.toEmbedding) R d hd hd' hR
      (generation S hs e) (by rw [← same, Set.ncard_image_of_injective _ e.injective]; exact bound)
  refine ⟨?_,Finite.of_injective e e.injective, ?_⟩
  · intro x
    have z := all (e x)
    rw [← same] at z
    obtain ⟨a,ha,h⟩ := z
    exact e.injective h ▸ ha
  · rw [Nat.card_congr e.toEquiv]
    exact size

private theorem atBase : Audit.A2948.claim_5 ↔ Audit.A2948s5.claim_1.{0} := by
  constructor
  · intro h G _ S R d hd hd' hR hs bound
    classical
    rw [← ball S R hR, Set.ncard_coe_finset] at bound
    obtain ⟨all,fin,size⟩ := h R d hd hd' hR G S ⟨⟨⟨hs.1,hs.2.1⟩,hs.2.2⟩,bound⟩
    rw [← ball S R hR]
    exact ⟨all, by infer_instance, size⟩
  · intro h R d hd hd' hR G _ _ S hs
    obtain ⟨⟨⟨ne,inv⟩,gen⟩,bound⟩ := hs
    have b := h G S R d hd hd' hR ⟨ne,inv,gen⟩ (by
      rw [← ball S R hR, Set.ncard_coe_finset]
      exact bound)
    rw [← ball S R hR] at b
    obtain ⟨all,fin,size⟩ := b
    exact ⟨all, Fintype.ofFinite G, size⟩

theorem solution : Audit.A2948.claim_5 ↔ Audit.A2948s5.claim_1.{u} := by
  constructor
  · intro h
    exact changeUniverse (atBase.mp h)
  · intro h
    exact atBase.mpr (changeUniverse h)

end Sub.S2948s5
