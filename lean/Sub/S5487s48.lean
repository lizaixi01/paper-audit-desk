import Mathlib
import Audit.A5487
import Audit.A5487s48

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S5487s48

-- Revalidation of the structural proof in Sub.S8520 originally submitted by ysuny1172.
open Audit.A5487
open Set Filter Topology
open scoped ENNReal
open Audit.A5487s48 (distLaw opLaw)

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

theorem leftEnd (f : Ddf) (b) : sSup (f '' Iio b) = leftD f b := by
  apply le_antisymm
  · exact sSup_le (by rintro _ ⟨i,u,rfl⟩;exact le_iSup₂_of_le i (mem_Iio.mp u) le_rfl)
  exact iSup_le fun i => iSup_le fun h => le_sSup ⟨i,h,rfl⟩

theorem lowerRect {T : Op} (d : Tri T) :
    LeftC T ↔ ∀ z, ContinuousWithinAt (Function.uncurry T) (Iic z) z := by
  constructor
  · rintro r ⟨x,y⟩
    apply tendsto_order.mpr
    constructor
    · intro b e
      change b < T x y at e
      have i := (bot_le.trans_lt e).trans_le (d.ct.fst x y)
      have j := (bot_le.trans_lt e).trans_le (d.ct.snd x y)
      rw [r x y i j] at e
      simp only [lt_iSup_iff] at e
      obtain ⟨u,w,v,g,t⟩ := e
      have a : ∀ᶠ z : U × U in 𝓝 (x,y), u < z.1 :=
        (continuous_fst.tendsto _).eventually (lt_mem_nhds w)
      have c : ∀ᶠ z : U × U in 𝓝 (x,y), v < z.2 :=
        (continuous_snd.tendsto _).eventually (lt_mem_nhds g)
      filter_upwards [a.filter_mono nhdsWithin_le_nhds,c.filter_mono nhdsWithin_le_nhds] with z q p
      exact t.trans_le (d.mono q.le p.le)
    intro b e
    filter_upwards [self_mem_nhdsWithin] with a v
    exact (d.mono v.1 v.2).trans_lt e
  intro c x y u v
  refine le_antisymm ?_ (iSup_le fun a => iSup_le fun i => iSup_le fun b => iSup_le fun j =>
    d.mono i.le j.le)
  let μ := (𝓝[<] x) ×ˢ (𝓝[<] y)
  have : (𝓝[<] x).NeBot := nhdsLT_neBot_of_exists_lt ⟨_,u⟩
  have : (𝓝[<] y).NeBot := nhdsLT_neBot_of_exists_lt ⟨_,v⟩
  have m : μ ≤ 𝓝[≤] (x,y) := by
    rw [show Iic (x,y) = Iic x ×ˢ Iic y by rfl,nhdsWithin_prod_eq]
    exact Filter.prod_mono (nhdsWithin_mono _ Iio_subset_Iic_self) (nhdsWithin_mono _ Iio_subset_Iic_self)
  apply le_of_tendsto ((c (x,y)).mono_left m)
  filter_upwards [Filter.prod_mem_prod self_mem_nhdsWithin self_mem_nhdsWithin] with z w
  exact le_iSup₂_of_le z.1 (mem_Iio.mp w.1) (le_iSup₂_of_le z.2 (mem_Iio.mp w.2) le_rfl)

theorem atFinite (L : OpL) (T : Op) (f : Ddf) (x : ℝ≥0∞) (e : x < ⊤) :
    ten L T f f x = sSup {z | ∃ u v, L u v < x ∧ z = T (f u) (f v)} := by
  exact le_antisymm ((ten_bound e.ne).mpr fun r s h => le_sSup ⟨r,s,h,rfl⟩)
    (sSup_le (by rintro _ ⟨r,s,h,rfl⟩;exact ten_term h))

set_option maxHeartbeats 100000 in
theorem solution : Audit.A5487.claim_48 ↔ Audit.A5487s48.claim_1 := by
  constructor
  · rintro h T L a b c d r ⟨i,j⟩ s ⟨k,l⟩ e f p q w bdy x y
    let F : Ddf := ⟨f,(dist _).mpr p⟩
    have t := (tri T).mpr a
    have z := (dual L).mpr c
    have g : ND F := (leftEnd F ⊤).symm.trans q
    have v := h T L ⟨t,(lowerRect t).mpr b⟩ ⟨z,(rect z).mpr d⟩ r s i j k l e F g w x y
    rw [atFinite L T F x y] at v
    exact ⟨v,(t.ct.fst _ _).trans_lt ((w (max_lt j l)).trans_eq p.2.1)⟩
  rintro h T L ⟨a,b⟩ ⟨c,d⟩ r s i j k l e F g w x y
  rw [atFinite L T F x y]
  exact (h T L ((tri _).mp a) ((lowerRect a).mp b) ((dual _).mp c) ((rect c).mp d)
    r ⟨i,j⟩ s ⟨k,l⟩ e F ((dist _).mp F.property) ((leftEnd F ⊤).trans g) w x y).1

end Sub.S5487s48
