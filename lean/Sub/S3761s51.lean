import Mathlib
import Audit.A3761
import Audit.A3761s51

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3761s51

open scoped BigOperators

private theorem two_colors : ∀ x y z : Bool, x ≠ z → y ≠ z → x = y := by decide

private theorem degree_agrees {V : Type} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : V) : Audit.A3761.deg G Finset.univ v = G.degree v := by
  classical
  unfold Audit.A3761.deg SimpleGraph.degree
  congr 1
  ext u
  simp [Audit.A3761.nb, SimpleGraph.mem_neighborFinset]

private theorem second_neighbors {V : Type} [Fintype V] (G : SimpleGraph V)
    (side : V → Bool) (hconn : G.Connected)
    (hcolor : ∀ x y, G.Adj x y → side x ≠ side y) {w v : V} (hwv : G.Adj w v) :
    Audit.A3761.nb G (Audit.A3761.shellG G w 2) v = Audit.A3761s51.twoLayers G w v := by
  classical
  ext u
  simp only [Audit.A3761.nb, Audit.A3761.shellG, Audit.A3761s51.twoLayers, Finset.mem_filter,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hdu, hvu⟩
    exact ⟨fun h => by subst u; simp at hdu, G.adj_symm hvu⟩
  · rintro ⟨huw, huv⟩
    have hvu := G.adj_symm huv
    have hshort : G.dist w u ≤ 2 := G.dist_le (SimpleGraph.Walk.cons hwv (.cons hvu .nil))
    have hne0 : G.dist w u ≠ 0 := fun h => huw (hconn.dist_eq_zero_iff.mp h).symm
    have hc₁ := hcolor w v hwv
    have hc₂ := hcolor u v huv
    have hwu : side w = side u := two_colors _ _ _ hc₁ hc₂
    have hne1 : G.dist w u ≠ 1 :=
      fun h => hcolor w u (SimpleGraph.dist_eq_one_iff_adj.mp h) hwu
    exact ⟨by omega, hvu⟩

private theorem parts_coloring {V : Type} [Fintype V] (G : SimpleGraph V)
    [DecidableEq V] {L R : Finset V}
    (hpart : Audit.A3761.bigraph G L R) (hcover : L ∪ R = Finset.univ) :
    ∀ x y, G.Adj x y → decide (x ∈ L) ≠ decide (y ∈ L) := by
  intro x y h hxy
  have hequiv : x ∈ L ↔ y ∈ L := by
    constructor <;> intro hm
    · by_contra hn
      simp [hm, hn] at hxy
    · by_contra hn
      simp [hm, hn] at hxy
  by_cases hx : x ∈ L
  · exact hpart.2.1 x hx y (hequiv.mp hx) h
  · have hy : y ∉ L := fun hz => hx (hequiv.mpr hz)
    have hu (z : V) : z ∈ L ∪ R := by rw [hcover]; exact Finset.mem_univ _
    exact hpart.2.2 x ((Finset.mem_union.mp (hu x)).resolve_left hx)
      y ((Finset.mem_union.mp (hu y)).resolve_left hy) h

theorem solution : Audit.A3761.claim_51 ↔ Audit.A3761s51.claim_1 := by
  classical
  unfold Audit.A3761.claim_51 Audit.A3761s51.claim_1
  constructor
  · intro h V instV G side w hconn hcolor hmax hd v hwv
    let L : Finset V := Finset.univ.filter (fun x => side x = side w)
    let R : Finset V := Finset.univ.filter (fun x => side x ≠ side w)
    have hpart : Audit.A3761.bigraph G L R := by
      refine ⟨Finset.disjoint_left.mpr ?_, ?_, ?_⟩
      · intro x hx hy
        exact (Finset.mem_filter.mp hy).2 (Finset.mem_filter.mp hx).2
      · intro x hx y hy e
        exact hcolor x y e ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm)
      · intro x hx y hy e
        have hx' := (Finset.mem_filter.mp hx).2
        have hy' := (Finset.mem_filter.mp hy).2
        have he : side x = side y := two_colors _ _ _ hx' hy'
        exact hcolor x y e he
    have hcover : L ∪ R = Finset.univ := by
      ext x
      rw [Finset.mem_union]
      refine ⟨fun _ => Finset.mem_univ _, fun _ => ?_⟩
      by_cases he : side x = side w
      · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩)
      · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩)
    have hc : Audit.A3761.maximumAt G Finset.univ w :=
      ⟨Finset.mem_univ _, fun u _ => by simpa only [degree_agrees] using hmax u⟩
    have hv : v ∈ Audit.A3761.shellG G w 1 := by
      simp [Audit.A3761.shellG, SimpleGraph.dist_eq_one_iff_adj, hwv]
    obtain ⟨t, ht, hs⟩ := h V G L R w hconn hpart hcover (by simp [L]) hc
      (by simpa only [degree_agrees] using hd) v hv
    rw [second_neighbors G side hconn hcolor hwv] at ht hs
    simp only [degree_agrees] at ht hs
    exact hs.trans (Finset.sum_congr rfl fun u hu => (ht u hu).2)
  · intro h V instV instDec G L R w hconn hpart hcover _ hmax hd v hv
    let side : V → Bool := fun x => decide (x ∈ L)
    have hcolor : ∀ x y, G.Adj x y → side x ≠ side y := parts_coloring G hpart hcover
    have hwv : G.Adj w v := by
      simpa [Audit.A3761.shellG, SimpleGraph.dist_eq_one_iff_adj] using hv
    have hmax' : ∀ u, G.degree u ≤ G.degree w := by
      intro u
      simpa only [degree_agrees] using hmax.2 u (Finset.mem_univ _)
    have hd' : 2 ≤ G.degree w := by simpa only [degree_agrees] using hd
    unfold Audit.A3761.edgeShare
    simp only [degree_agrees]
    rw [second_neighbors G side hconn hcolor hwv]
    refine ⟨fun _ => 1 / ((G.degree w : ℝ) * (G.degree v : ℝ) * ((G.degree v : ℝ) - 1)),
      ?_, h V G side w hconn hcolor hmax' hd' v hwv⟩
    intro u hu
    have hp : u ≠ w ∧ G.Adj u v := by
      simpa only [Audit.A3761s51.twoLayers, Finset.mem_filter, Finset.mem_univ, true_and] using hu
    have hsub : ({u,w} : Finset V) ⊆ G.neighborFinset v := by
      intro x hx
      rw [SimpleGraph.mem_neighborFinset]
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact G.adj_symm hp.2
      · rw [Finset.mem_singleton.mp hx]
        exact G.adj_symm hwv
    have hv' : 2 ≤ G.degree v := by
      change 2 ≤ (G.neighborFinset v).card
      rw [← Finset.card_pair hp.1]
      exact Finset.card_le_card hsub
    have F : (2 : ℝ) ≤ G.degree v := by exact_mod_cast hv'
    have D : (2 : ℝ) ≤ G.degree w := by exact_mod_cast hd'
    exact ⟨mul_pos (mul_pos (by linarith) (by linarith)) (by linarith), rfl⟩

end Sub.S3761s51
