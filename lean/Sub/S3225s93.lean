import Mathlib
import Audit.A3225
import Audit.A3225s93

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3225s93

private theorem pseudo_agrees {X : Type} (d : X → X → ℝ) :
    Audit.A3225.grPseudo d ↔ Audit.A3225s93.metricLaws d :=
  ⟨fun ⟨hp,hz,hs,ht⟩ => ⟨hz,hs,ht,hp⟩, fun ⟨hz,hs,ht,hp⟩ => ⟨hp,hz,hs,ht⟩⟩

private theorem controls_agree (X Y : Audit.A3225.GrSpace) (f : X.X → Y.X) :
    (∃ A, Audit.A3225.grEmb X Y A f) ↔ Audit.A3225s93.controlled X.d Y.d f := by
  constructor
  · intro ⟨A,h⟩
    exact ⟨A.l,A.u,A.incL,A.incU,fun t ht => ⟨A.posL t ht,A.posU t ht⟩,A.proper,
      fun x y => (h x y).1,fun x y => (h x y).2⟩
  · intro ⟨l,u,hl,hu,hpos,hproper,hbound₁,hbound₂⟩
    exact ⟨⟨l,u,fun t ht => (hpos t ht).1,fun t ht => (hpos t ht).2,hl,hu,hproper⟩,
      fun x y => ⟨hbound₁ x y,hbound₂ x y⟩⟩

private theorem coarse_agrees (X Y : Audit.A3225.GrSpace) (f : X.X → Y.X) :
    Audit.A3225.grCoarse X Y f ↔ Audit.A3225s93.coarseMap X.d Y.d f := by
  constructor
  · intro ⟨A,B,c,hc,g,hf,hg,hX,hY⟩
    exact ⟨g,(controls_agree X Y f).mp ⟨A,hf⟩,(controls_agree Y X g).mp ⟨B,hg⟩,c,hc,hX,hY⟩
  · intro ⟨g,hf,hg,c,hc,hX,hY⟩
    obtain ⟨A,hA⟩ := (controls_agree X Y f).mpr hf
    obtain ⟨B,hB⟩ := (controls_agree Y X g).mpr hg
    exact ⟨A,B,c,hc,g,hA,hB,hX,hY⟩


open Finset
open scoped Classical

private theorem net_agrees (M : Audit.A3225.GrSpace) (S : Set M.X) :
    Audit.A3225.grNet M S ↔ Audit.A3225s93.net M.d S := by
  constructor
  · intro ⟨⟨r,hr,hsep⟩,R,hR,hd⟩
    refine ⟨⟨r,hr,?_⟩,R,hR,?_⟩
    · intro x y hxy
      exact hsep x.val x.property y.val y.property (fun h => hxy (Subtype.ext h))
    · intro x
      obtain ⟨y,hy,h⟩ := hd x
      exact ⟨⟨y,hy⟩,h⟩
  · intro ⟨⟨r,hr,hsep⟩,R,hR,hd⟩
    refine ⟨⟨r,hr,?_⟩,R,hR,?_⟩
    · intro x hx y hy hxy
      exact hsep ⟨x,hx⟩ ⟨y,hy⟩ (fun h => hxy (congrArg Subtype.val h))
    · intro x
      obtain ⟨y,hy⟩ := hd x
      exact ⟨y.val,y.property,hy⟩

private theorem covers_agree (M : Audit.A3225.GrSpace) :
    Audit.A3225.grGeom M ↔ Audit.A3225s93.boundedCover M.d := by
  classical
  constructor
  · intro ⟨r,hr,h⟩
    refine ⟨r,hr,?_⟩
    intro R hR
    obtain ⟨N,hN,hn⟩ := h R hR
    refine ⟨N,hN,?_⟩
    intro x
    obtain ⟨f,hf⟩ := hn x
    refine ⟨univ.image f, Finset.card_image_le.trans (Fintype.card_fin N).le,?_⟩
    intro y hy
    obtain ⟨i,hi⟩ := hf y hy
    exact ⟨f i,Finset.mem_image.mpr ⟨i,Finset.mem_univ i,rfl⟩,hi⟩
  · intro ⟨r,hr,h⟩
    refine ⟨r,hr,?_⟩
    intro R hR
    obtain ⟨N,hN,hn⟩ := h R hR
    refine ⟨N,hN,?_⟩
    intro x
    obtain ⟨C,hC,hcover⟩ := hn x
    let e : C ≃ Fin C.card := Fintype.equivFinOfCardEq (Fintype.card_coe C)
    let f (i : Fin N) : M.X := if hi : i.val < C.card then (e.symm ⟨i.val,hi⟩).val else x
    refine ⟨f,?_⟩
    intro y hy
    obtain ⟨z,hz,hd⟩ := hcover y hy
    let j := e ⟨z,hz⟩
    refine ⟨⟨j.val,lt_of_lt_of_le j.isLt hC⟩,?_⟩
    unfold f
    rw [dif_pos j.isLt]
    change M.d (e.symm (e ⟨z,hz⟩)).val y < r
    rw [Equiv.symm_apply_apply]
    exact hd

private theorem counts_agree (M : Audit.A3225.GrSpace) (S : Set M.X) :
    Audit.A3225.grDiscrGeom M S ↔ Audit.A3225s93.boundedCounts M.d S := by
  classical
  constructor
  · intro h R hR
    obtain ⟨N,hN,hn⟩ := h R hR
    refine ⟨N,hN,?_⟩
    intro x hx A hA
    apply Nat.le_of_not_gt
    intro hcard
    let e : A ≃ Fin A.card := Fintype.equivFinOfCardEq (Fintype.card_coe A)
    let j : Fin (N+1) ↪ Fin A.card := Fin.castLEEmb (Nat.succ_le_of_lt hcard)
    let f : Fin (N+1) → M.X := fun i => (e.symm (j i)).val
    exact hn x hx f (fun i => hA _ (e.symm (j i)).property)
      (Subtype.val_injective.comp (e.symm.injective.comp j.injective))
  · intro h R hR
    obtain ⟨N,hN,hn⟩ := h R hR
    refine ⟨N,hN,?_⟩
    intro x hx f hf hinj
    have ha := hn x hx (univ.image f) (fun y hy => by
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hy
      exact hf i)
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin] at ha
    exact Nat.not_succ_le_self N ha

set_option maxHeartbeats 100000 in
theorem solution : Audit.A3225.claim_93 ↔ Audit.A3225s93.claim_1 := by
  unfold Audit.A3225.claim_93 Audit.A3225s93.claim_1
  constructor
  · intro first X tX d hd hT2 hsc hchart hcont hball S hnet
    let M := Audit.A3225.grAsSpace d ((pseudo_agrees d).mpr hd)
    letI : TopologicalSpace M.X := tX
    have hm : @Audit.A3225.grMan M _ := ⟨hT2,hsc,hchart,hcont,hball⟩
    obtain ⟨hinclusion,hother,hcover⟩ := first M hm S ((net_agrees M S).mpr hnet)
    refine ⟨(coarse_agrees (Audit.A3225.grMetricSub M S) M _).mp hinclusion,?_,?_⟩
    · intro T hT
      obtain ⟨f,hf⟩ := hother T ((net_agrees M T).mpr hT)
      exact ⟨f,(coarse_agrees (Audit.A3225.grMetricSub M S) (Audit.A3225.grMetricSub M T) f).mp hf⟩
    · intro h
      exact (counts_agree M S).mp (hcover ((covers_agree M).mpr h))
  · intro second M _ ⟨hT2,hsc,hchart,hcont,hball⟩ S hnet
    obtain ⟨hinclusion,hother,hcover⟩ := second M.X M.d ⟨M.self,M.comm,M.tri,M.pos⟩
      hT2 hsc hchart hcont hball S ((net_agrees M S).mp hnet)
    refine ⟨(coarse_agrees (Audit.A3225.grMetricSub M S) M _).mpr hinclusion,?_,?_⟩
    · intro T hT
      obtain ⟨f,hf⟩ := hother T ((net_agrees M T).mp hT)
      exact ⟨f,(coarse_agrees (Audit.A3225.grMetricSub M S) (Audit.A3225.grMetricSub M T) f).mpr hf⟩
    · intro h
      exact (counts_agree M S).mpr (hcover ((covers_agree M).mp h))

end Sub.S3225s93
