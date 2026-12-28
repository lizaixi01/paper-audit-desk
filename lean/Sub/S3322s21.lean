import Mathlib
import Audit.A3322
import Audit.A3322s21

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3322s21

open SimpleGraph Finset Audit.A3322
open scoped Classical

private abbrev gen := @Audit.A3322s21.IsEdgeMetricGenerator
private abbrev basis := @Audit.A3322s21.IsEdgeMetricBasis

private theorem same {V : Type*} (G : SimpleGraph V) (S : Finset V) :
    IsEdgeMetricGenerator G S ↔ S.Nonempty ∧ gen G S := by
  constructor
  · rintro ⟨ne,h⟩
    refine ⟨ne,?_⟩
    intro a b c d ab cd diff
    have neq : s(a,b) ≠ s(c,d) := by
      rw [ne_eq,Sym2.eq_iff]
      tauto
    obtain ⟨x,hx,p⟩ := h s(a,b) ab s(c,d) cd neq
    refine ⟨x,hx,?_⟩
    change min (G.dist a x) (G.dist b x) ≠ min (G.dist c x) (G.dist d x) at p
    simpa only [SimpleGraph.dist_comm (v := x)] using p
  · rintro ⟨ne,h⟩
    refine ⟨ne,?_⟩
    intro a ha b hb neq
    induction a using Sym2.inductionOn with
    | _ x y =>
      induction b using Sym2.inductionOn with
      | _ u v =>
        rw [ne_eq,Sym2.eq_iff] at neq
        obtain ⟨w,hw,p⟩ := h x y u v ha hb (by tauto)
        refine ⟨w,hw,?_⟩
        change min (G.dist x w) (G.dist y w) ≠ min (G.dist u w) (G.dist v w)
        simpa only [SimpleGraph.dist_comm (u := w)] using p

private theorem minimal {V : Type*} [Fintype V] (G : SimpleGraph V) (S : Finset V) :
    IsEdgeMetricBasis G S ↔ IsEdgeMetricGenerator G S ∧
      ∀ T : Finset V, IsEdgeMetricGenerator G T → S.card ≤ T.card := by
  let C : Set ℕ := {k | ∃ T : Finset V, T.card = k ∧ IsEdgeMetricGenerator G T}
  constructor
  · rintro ⟨p,q⟩
    exact ⟨p, fun T h => q.le.trans (Nat.sInf_le (show T.card ∈ C from ⟨T,rfl,h⟩))⟩
  · rintro ⟨p,q⟩
    have m : S.card ∈ C := ⟨S,rfl,p⟩
    obtain ⟨T,e,r⟩ := Nat.sInf_mem (show C.Nonempty from ⟨_,m⟩)
    exact ⟨p,le_antisymm ((q T r).trans e.le) (Nat.sInf_le m)⟩

private theorem genMap {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ≃g H) {S : Finset V} (h : gen G S) :
    gen H (S.map f.toEquiv.toEmbedding) := by
  intro a b c d ab cd diff
  obtain ⟨x,rfl⟩ := f.surjective a
  obtain ⟨y,rfl⟩ := f.surjective b
  obtain ⟨u,rfl⟩ := f.surjective c
  obtain ⟨v,rfl⟩ := f.surjective d
  rw [f.map_adj_iff] at ab cd
  simp only [ne_eq,f.injective.eq_iff] at diff
  obtain ⟨z,hz,p⟩ := h x y u v ab cd diff
  exact ⟨f z,mem_map.mpr ⟨z,hz,rfl⟩,by simpa only [f.dist_eq] using p⟩

private theorem basisMap {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ≃g H) {S : Finset V} (h : basis G S) :
    basis H (S.map f.toEquiv.toEmbedding) := by
  refine ⟨genMap f h.1,fun T p => ?_⟩
  simpa only [card_map] using h.2 _ (genMap f.symm p)

private theorem sourceBasis {V : Type*} [Fintype V] (G : SimpleGraph V)
    (S : Finset V) (h : basis G S) (ne : S.Nonempty) : IsEdgeMetricBasis G S := by
  apply (minimal G S).mpr
  exact ⟨(same G S).mpr ⟨ne,h.1⟩,fun T genT => h.2 T ((same G T).mp genT).2⟩

private theorem tiny {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (h : gen G ∅) (v : V) : G.degree v ≤ 1 := by
  rw [← G.ncard_neighborSet v]
  apply (Set.ncard_le_one (Set.toFinite _)).mpr
  intro x hx y hy
  by_contra ne
  have a : G.Adj v x := hx
  have b : G.Adj v y := hy
  obtain ⟨z,hz,_⟩ := h v x v y a b ⟨Or.inr ne,Or.inl b.ne⟩
  exact notMem_empty _ hz

universe u

theorem solution : Audit.A3322.claim_21 ↔ Audit.A3322s21.claim_1.{u} := by
  constructor
  · intro h V ft dec G conn S k ok card v hv
    subst k
    let e := Fintype.equivFin V
    let F := SimpleGraph.Iso.map e G
    have bs := sourceBasis _ _ (basisMap F ok) ⟨F v,mem_map.mpr ⟨v,hv,rfl⟩⟩
    have b := h _ _ _ (F.connected_iff.mp conn) bs (F v) (mem_map.mpr ⟨v,hv,rfl⟩)
    rw [card_map,F.degree_eq] at b
    rwa [G.ncard_neighborSet]
  · intro h V ft dec G rel S conn ok v hv
    by_cases e : gen G ∅
    · exact (tiny G e v).trans (Nat.one_le_pow _ _ (by decide))
    have b : basis G S := by
      refine ⟨((same _ _).mp ok.1).2,fun T r => ?_⟩
      have ne : T.Nonempty := by
        by_contra he
        exact e ((Finset.not_nonempty_iff_eq_empty.mp he) ▸ r)
      exact ((minimal _ _).mp ok).2 _ ((same _ _).mpr ⟨ne,r⟩)
    let F := SimpleGraph.Iso.map (Equiv.ulift.{u}.symm : V ≃ ULift.{u} V) G
    have bound := h _ _ (F.connected_iff.mp conn) _ _ (basisMap F b) rfl (F v)
      (mem_map.mpr ⟨v,hv,rfl⟩)
    rw [card_map,SimpleGraph.ncard_neighborSet,F.degree_eq] at bound
    exact bound

end Sub.S3322s21
