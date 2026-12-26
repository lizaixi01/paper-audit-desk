import Mathlib
import Audit.A9478
import Audit.A9478s3

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9478s3

open Classical SimpleGraph Audit.A9478 Audit.A9478s3

universe u

theorem cycles_agree {V : Type} {G : SimpleGraph V} {l : ℕ} (hl : 3 ≤ l) :
    HasSimpleCycleOfLength G l ↔ ∃ (v : V) (p : G.Walk v v), p.IsCycle ∧ p.length = l := by
  rw [← cycleGraph_isContained_iff (show 2 < l from hl)]
  obtain ⟨k, rfl⟩ : ∃ k, l = k + 2 := ⟨l - 2, by omega⟩
  let e := ZMod.finEquiv (k+2)
  constructor
  · rintro ⟨c, hinj, step⟩
    refine ⟨⟨fun x => c (e x), fun {i j} hij => ?_⟩, hinj.comp e.injective⟩
    rcases cycleGraph_adj.mp hij with h | h
    · rw [sub_eq_iff_eq_add'.mp h, map_add, map_one]
      exact (step (e j)).symm
    · rw [sub_eq_iff_eq_add'.mp h, map_add, map_one]
      exact step (e i)
  · rintro ⟨copy⟩
    refine ⟨fun z => copy (e.symm z), copy.injective.comp e.symm.injective, ?_⟩
    intro z
    apply copy.toHom.map_rel
    rw [map_add, map_one]
    exact cycleGraph_adj.mpr (Or.inr (by abel))

theorem girth_agrees {V : Type} {G : SimpleGraph V} {m : ℕ} :
    OddGirthAtLeast G m ↔
      ∀ (u : V) (c : G.Walk u u), c.IsCycle → Odd c.length → m ≤ c.length := by
  constructor
  · intro h v p hp odd
    apply le_of_not_gt
    intro lt
    exact h _ hp.three_le_length odd lt ((cycles_agree hp.three_le_length).mpr ⟨v,p,hp,rfl⟩)
  · intro h l hl odd lt cyc
    obtain ⟨v,p,hp,rfl⟩ := (cycles_agree hl).mp cyc
    exact lt.not_ge (h v p hp odd)

theorem map_girth {V : Type*} {W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {m : ℕ} (h : OddGirthAtLeast H m) : OddGirthAtLeast G m := by
  rintro l hl odd lt ⟨c, inj, adj⟩
  exact h l hl odd lt ⟨fun z => e (c z), e.injective.comp inj, fun z => e.map_rel_iff.mpr (adj z)⟩

theorem degrees_agree {V : Type} {W : Type u} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (v : V) :
    deg1910 G v = graphDegree H (e v) := by
  let : Fintype ↑(G.neighborSet v) := Fintype.ofFinite _
  have hd : deg1910 G v = Nat.card ↑(G.neighborSet v) := by
    rw [Nat.card_eq_fintype_card, G.card_neighborSet_eq_degree]
    rfl
  exact hd.trans (Nat.card_congr (e.mapNeighborSet v))

theorem colors_agree {V : Type} {W : Type u} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : G.IsBipartite ↔ IsBipartiteGraph H := by
  let b : Bool ≃ Fin 2 := Fintype.equivFinOfCardEq (by simp)
  constructor
  · rintro ⟨f⟩
    exact ⟨fun w => b.symm (f (e.symm w)), fun {_ _} hw eq =>
      f.valid (e.symm.map_rel_iff.mpr hw) (b.symm.injective eq)⟩
  · rintro ⟨c, hc⟩
    exact ⟨Coloring.mk (fun v => b (c (e v))) (fun {_ _} hv eq =>
      hc (e.map_rel_iff.mpr hv) (b.injective eq))⟩

theorem solution : Audit.A9478.claim_3 ↔ Audit.A9478s3.claim_1.{u} := by
  constructor
  · intro h W inst H n k hk hn gir deg
    let f := (Fintype.equivFin W).symm
    let G := H.comap f
    let e : G ≃g H := SimpleGraph.Iso.comap f H
    apply (colors_agree e).mp
    refine h _ G k n hk ((Fintype.card_congr e.toEquiv).trans hn)
      (girth_agrees.mp (map_girth e gir)) ?_
    intro v
    rw [degrees_agree e]
    exact deg _
  · intro h V inst de G k n hk hn gir deg
    let f : ULift.{u} V ≃ V := Equiv.ulift
    let H := G.comap f
    let e : G ≃g H := (SimpleGraph.Iso.comap f G).symm
    apply (colors_agree e).mpr
    refine h H n k hk ((Fintype.card_congr e.symm.toEquiv).trans hn)
      (map_girth e.symm (girth_agrees.mpr gir)) ?_
    intro w
    obtain ⟨v, rfl⟩ := e.surjective w
    rw [← degrees_agree e]
    exact deg v

end Sub.S9478s3
