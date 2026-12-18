import Audit.A3054
import Audit.A3054s5

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3054s5

open SimpleGraph Finset

universe u v w z

theorem copyEmbedding {V : Type u} {W : Type v} (H : SimpleGraph V) (G : SimpleGraph W) :
    Audit.A3054s5.HasInducedCopy H G ↔
      ∃ f : V ↪ W, ∀ a b, G.Adj (f a) (f b) ↔ H.Adj a b := by
  unfold Audit.A3054s5.HasInducedCopy
  constructor
  · rintro ⟨S,⟨iso⟩⟩
    let f : V ↪ W := iso.toEquiv.toEmbedding.trans (Function.Embedding.subtype (fun x => x ∈ S))
    exact ⟨f,fun _ _ => iso.map_adj_iff⟩
  · rintro ⟨f,hf⟩
    refine ⟨Set.range f,⟨{toEquiv := Equiv.ofInjective f f.injective, map_rel_iff' := ?_}⟩⟩
    intro a b
    exact hf a b

theorem copyInvariance {V : Type u} {W : Type v} {V' : Type w} {W' : Type z}
    (H : SimpleGraph V) (G : SimpleGraph W) (e : V' ≃ V) (t : W' ≃ W) :
    Audit.A3054s5.HasInducedCopy (H.comap e) (G.comap t) ↔ Audit.A3054s5.HasInducedCopy H G := by
  rw [copyEmbedding, copyEmbedding]
  constructor
  · rintro ⟨f,hf⟩
    let j : V ↪ W := e.symm.toEmbedding.trans (f.trans t.toEmbedding)
    refine ⟨j,fun a b => ?_⟩
    have hh := hf (e.symm a) (e.symm b)
    change G.Adj (t (f (e.symm a))) (t (f (e.symm b))) ↔ H.Adj (e (e.symm a)) (e (e.symm b)) at hh
    rw [e.apply_symm_apply a, e.apply_symm_apply b] at hh
    exact hh
  · rintro ⟨f,hf⟩
    let j : V' ↪ W' := e.toEmbedding.trans (f.trans t.symm.toEmbedding)
    refine ⟨j,fun a b => ?_⟩
    change G.Adj (t (t.symm (f (e a)))) (t (t.symm (f (e b)))) ↔ H.Adj (e a) (e b)
    rw [t.apply_symm_apply (f (e a)),t.apply_symm_apply (f (e b))]
    exact hf (e a) (e b)

theorem transportPairs {V : Type u} {W : Type v} (t : V ≃ W) (G : SimpleGraph W) (r : ℝ)
    (h : ∃ A B : Finset V, Disjoint A B ∧ r ≤ (A.card : ℝ) ∧ r ≤ (B.card : ℝ) ∧
      ((∀ a ∈ A, ∀ b ∈ B, (G.comap t).Adj a b) ∨ (∀ a ∈ A, ∀ b ∈ B, ¬ (G.comap t).Adj a b))) :
    ∃ A B : Finset W, Disjoint A B ∧ r ≤ (A.card : ℝ) ∧ r ≤ (B.card : ℝ) ∧
      ((∀ a ∈ A, ∀ b ∈ B, G.Adj a b) ∨ (∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b)) := by
  obtain ⟨A,B,hd,hA,hB,hpair⟩ := h
  refine ⟨A.map t.toEmbedding,B.map t.toEmbedding,(disjoint_map _).mpr hd,?_,?_,?_⟩
  · rw [card_map]
    exact hA
  · rw [card_map]
    exact hB
  · rcases hpair with hp | hp
    · left
      intro a ha b hb
      obtain ⟨i,hi,rfl⟩ := mem_map.mp ha
      obtain ⟨j,hj,rfl⟩ := mem_map.mp hb
      exact hp i hi j hj
    · right
      intro a ha b hb
      obtain ⟨i,hi,rfl⟩ := mem_map.mp ha
      obtain ⟨j,hj,rfl⟩ := mem_map.mp hb
      exact hp i hi j hj

set_option maxHeartbeats 100000 in
theorem solution : Audit.A3054.claim_5 ↔ Audit.A3054s5.claim_1.{u,v} := by
  unfold Audit.A3054.claim_5 Audit.A3054s5.claim_1
  constructor
  · intro h V ft H
    let e : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
    obtain ⟨δ,hδ,hH⟩ := h (Fintype.card V) (H.comap e)
    refine ⟨δ,hδ,fun W ftW de G hf => ?_⟩
    let t : Fin (Fintype.card W) ≃ W := (Fintype.equivFin W).symm
    have hfree : Audit.A3054.IsInducedFree (G.comap t) (H.comap e) := by
      intro hc
      exact hf ((copyInvariance H G e t).mp ((copyEmbedding _ _).mpr hc))
    exact transportPairs t G _ (hH (Fintype.card W) (G.comap t) hfree)
  · intro h m H
    let e : ULift.{u} (Fin m) ≃ Fin m := Equiv.ulift
    obtain ⟨δ,hδ,hH⟩ := h (ULift.{u} (Fin m)) (H.comap e)
    refine ⟨δ,hδ,fun n G hfree => ?_⟩
    let t : ULift.{v} (Fin n) ≃ Fin n := Equiv.ulift
    have hf : ¬ Audit.A3054s5.HasInducedCopy (H.comap e) (G.comap t) := by
      intro hc
      exact hfree ((copyEmbedding _ _).mp ((copyInvariance H G e t).mp hc))
    have hp := hH (ULift.{v} (Fin n)) (G.comap t) hf
    have hcard : Fintype.card (ULift.{v} (Fin n)) = n :=
      (Fintype.card_congr t).trans (Fintype.card_fin n)
    rw [hcard] at hp
    exact transportPairs t G _ hp

end Sub.S3054s5
