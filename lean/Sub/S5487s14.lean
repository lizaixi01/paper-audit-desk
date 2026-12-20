import Mathlib
import Audit.A5487
import Audit.A5487s14

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S5487s14

-- Revalidation of the structural proof in Sub.S8499 originally submitted by ysuny1172.
open Audit.A5487
open Set Filter Topology
open scoped ENNReal
open Audit.A5487s14 (distLaw opLaw inverse level)

theorem dist (f : ℝ≥0∞ → U) : DCond f ↔ distLaw f := by
  constructor
  · rintro ⟨u,a,b,g⟩
    exact ⟨a,b,u,fun i h => g i h.1 h.2⟩
  rintro ⟨a,b,u,g⟩
  exact ⟨u,a,b,fun i p q => g i ⟨p,q⟩⟩

theorem tri (T : Op) : Tri T ↔ opLaw 1 T := by
  constructor
  · intro h
    exact ⟨h.unit,h.comm,fun a b c => (h.assoc a b c).symm,
      fun _ _ _ h' => h.mono le_rfl h',fun _ _ _ h' => h.mono h' le_rfl⟩
  rintro ⟨e,w,u,p,q⟩
  exact ⟨⟨fun x => (w _ _).trans (e _),w,by intro x y z t a b;exact (q y a).trans (p z b)⟩,fun a b c => (u a b c).symm⟩

theorem dual (L : OpL) : Conorm L ↔ opLaw 0 L := by
  constructor
  · intro h
    exact ⟨h.unit,h.comm,fun a b c => (h.assoc a b c).symm,
      fun _ _ _ h' => h.mono le_rfl h',fun _ _ _ h' => h.mono h' le_rfl⟩
  rintro ⟨e,w,u,p,q⟩
  exact ⟨by intro x y z t a b;exact (q y a).trans (p z b),
    fun x => ⟨e x,(w _ _).trans (e _)⟩,w,fun a b c => (u a b c).symm⟩

theorem rect {L : OpL} (d : Conorm L) :
    RC L ↔ ∀ z, ContinuousWithinAt (Function.uncurry L) (Ici z) z := by
  constructor
  · rintro r ⟨x,y⟩
    apply tendsto_order.mpr
    constructor
    · intro b e
      filter_upwards [self_mem_nhdsWithin] with a v
      exact e.trans_le (d.mono v.1 v.2)
    intro b e
    change L x y < b at e
    obtain ⟨u,w,v,g,t⟩ := lift_lower (show LGood L from ⟨d,r⟩) e
    have a : ∀ᶠ z : ℝ≥0∞ × ℝ≥0∞ in 𝓝 (x,y), z.1 < u :=
      (continuous_fst.tendsto _).eventually (gt_mem_nhds w)
    have c : ∀ᶠ z : ℝ≥0∞ × ℝ≥0∞ in 𝓝 (x,y), z.2 < v :=
      (continuous_snd.tendsto _).eventually (gt_mem_nhds g)
    filter_upwards [a.filter_mono nhdsWithin_le_nhds,c.filter_mono nhdsWithin_le_nhds] with z q p
    exact (d.mono q.le p.le).trans_lt t
  intro c x y u v
  refine le_antisymm (le_iInf fun a => le_iInf fun i => le_iInf fun b => le_iInf fun j =>
    d.mono i.le j.le) ?_
  let μ := (𝓝[>] x) ×ˢ (𝓝[>] y)
  have : (𝓝[>] x).NeBot := nhdsGT_neBot_of_exists_gt ⟨_,u⟩
  have : (𝓝[>] y).NeBot := nhdsGT_neBot_of_exists_gt ⟨_,v⟩
  have m : μ ≤ 𝓝[≥] (x,y) := by
    rw [show Ici (x,y) = Ici x ×ˢ Ici y by rfl,nhdsWithin_prod_eq]
    exact Filter.prod_mono (nhdsWithin_mono _ Ioi_subset_Ici_self) (nhdsWithin_mono _ Ioi_subset_Ici_self)
  apply ge_of_tendsto ((c (x,y)).mono_left m)
  filter_upwards [Filter.prod_mem_prod self_mem_nhdsWithin self_mem_nhdsWithin] with z w
  exact iInf₂_le_of_le z.1 (mem_Ioi.mp w.1) (iInf₂_le_of_le z.2 (mem_Ioi.mp w.2) le_rfl)

theorem value (L : OpL) (u v : U → ℝ≥0∞) (y : U) : printedK L u v y=level L u v y := by
  unfold printedK level
  apply le_antisymm
  · apply le_sInf
    rintro _ ⟨a,b,e,rfl⟩
    exact iInf_le_of_le a (iInf₂_le_of_le b e le_rfl)
  exact le_iInf fun a => le_iInf fun b => le_iInf fun e => sInf_le ⟨a,b,e,rfl⟩

set_option maxHeartbeats 100000 in
theorem solution : Audit.A5487.claim_14 ↔ Audit.A5487s14.claim_1 := by
  constructor
  · intro h T L a b c d f g p q x y e
    let F : Ddf := ⟨f,(dist _).mpr p⟩
    let G : Ddf := ⟨g,(dist _).mpr q⟩
    have z := (dual L).mpr c
    rw [←value]
    exact h T L ((tri T).mpr a) b ⟨z,(rect z).mpr d⟩ _ ⟨F,rfl⟩ _ ⟨G,rfl⟩ x y e
  rintro h T L a b ⟨c,d⟩ _ ⟨F,rfl⟩ _ ⟨G,rfl⟩ x y e
  rw [value]
  exact h T L ((tri _).mp a) b ((dual _).mp c) ((rect c).mp d) F G
    ((dist _).mp F.property) ((dist _).mp G.property) x y e

end Sub.S5487s14
