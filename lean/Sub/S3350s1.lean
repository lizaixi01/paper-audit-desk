import Mathlib
import Audit.A3350
import Audit.A3350s1

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3350s1

open Audit.A3350 Audit.A3350s1 Classical Finset

theorem nb_degree {V : Type} [Fintype V] (G : SimpleGraph V) (v : V) :
    dg G v = G.degree v := by
  rw [dg, ← G.card_neighborFinset_eq_degree]
  congr 1
  ext u
  exact mem_nb.trans (G.mem_neighborFinset v u).symm

universe u

theorem double_edges {V : Type u} [Fintype V] (G : SimpleGraph V) (f : V → V → ℝ)
    (hs : ∀ u v, f u v = f v u) :
    (∑ u : V, (G.neighborFinset u).sum (fun v => f u v)) =
      2 * ∑ e ∈ G.edgeFinset, f e.out.1 e.out.2 := by
  let F : G.Dart → ℝ := fun d => f d.fst d.snd
  calc
    _ = ∑ d : G.Dart, F d := by
      rw [← sum_fiberwise univ (fun d : G.Dart => d.fst) F]
      refine sum_congr rfl fun u _ => ?_
      rw [G.dart_fst_fiber, sum_image (G.dartOfNeighborSet_injective u).injOn]
      exact sum_subtype (p := fun v => v ∈ G.neighborSet u) (G.neighborFinset u)
        (fun v => G.mem_neighborFinset u v) (fun v => f u v)
    _ = _ := by
      have h : ∀ d ∈ (univ : Finset G.Dart), d.edge ∈ G.edgeFinset :=
        fun d _ => G.mem_edgeFinset.mpr d.edge_mem
      rw [← sum_fiberwise_of_maps_to (g := SimpleGraph.Dart.edge) h F, mul_sum]
      refine sum_congr rfl fun e he => ?_
      have ho : s(e.out.1, e.out.2) = e := Quot.out_eq e
      let d : G.Dart := ⟨e.out, by
        have hh : s(e.out.1, e.out.2) ∈ G.edgeSet := ho.symm ▸ G.mem_edgeFinset.mp he
        exact hh⟩
      have hd : d.edge = e := ho
      have fib : (univ.filter fun a : G.Dart => a.edge = e) = {d, d.symm} := by
        rw [← hd, d.edge_fiber]
      rw [fib, sum_insert (by simpa using d.symm_ne.symm), sum_singleton]
      change f e.out.1 e.out.2 + f e.out.2 e.out.1 = _
      rw [hs e.out.2 e.out.1, two_mul]

theorem weight_transport {V : Type} {W : Type u} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (f : ℕ → ℕ → ℝ) :
    (∑ u : V, (nb G u).sum (fun v => f (dg G u) (dg G v))) =
      ∑ x : W, (H.neighborFinset x).sum (fun y => f (H.degree x) (H.degree y)) := by
  refine sum_equiv e.toEquiv (fun _ => by simp) fun u _ => ?_
  refine sum_equiv e.toEquiv (fun v => ?_) fun v _ => ?_
  · change v ∈ nb G u ↔ e v ∈ H.neighborFinset (e u)
    rw [mem_nb, H.mem_neighborFinset, e.map_rel_iff]
  · change f (dg G u) (dg G v) = f (H.degree (e u)) (H.degree (e v))
    rw [e.degree_eq, e.degree_eq, nb_degree, nb_degree]

theorem same_index {V : Type} {W : Type u} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) : R G = randicIndex H := by
  unfold R randicIndex
  rw [weight_transport e (fun a b => 1 / Real.sqrt ((a : ℝ) * b)),
      double_edges H (fun u v => 1 / Real.sqrt ((H.degree u : ℝ) * H.degree v))
        (by intro u v; rw [mul_comm (H.degree u : ℝ)])]
  ring

theorem same_gap {V : Type} {W : Type u} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    (1 / 4 : ℝ) * ∑ u : V, (nb G u).sum (fun v => (hgt G u - hgt G v)^2) =
    ∑ p ∈ H.edgeFinset, (1 / 2 : ℝ) *
      (1 / Real.sqrt (H.degree p.out.1 : ℝ) - 1 / Real.sqrt (H.degree p.out.2 : ℝ))^2 := by
  unfold hgt
  rw [weight_transport e (fun a b => (1 / Real.sqrt (a : ℝ) - 1 / Real.sqrt (b : ℝ))^2),
      double_edges H (fun x y =>
        (1 / Real.sqrt (H.degree x : ℝ) - 1 / Real.sqrt (H.degree y : ℝ))^2)
        (by intro u v; ring), ← mul_sum]
  ring

theorem solution : Audit.A3350.claim_1 ↔ Audit.A3350s1.claim_1.{u} := by
  constructor
  · intro h n W inst H hn hne
    let f := (Fintype.equivFin W).symm
    let G := H.comap f
    let e : G ≃g H := SimpleGraph.Iso.comap f H
    have hp : ∀ v, dg G v ≠ 0 := by
      intro v
      rw [nb_degree]
      obtain ⟨w, hw⟩ := hne (e v)
      apply Nat.ne_of_gt
      apply (G.degree_pos_iff_exists_adj v).mpr
      exact ⟨e.symm w, e.map_rel_iff.mp (by simpa using hw)⟩
    have eq := h _ G hp
    rw [same_index e, same_gap e, Fintype.card_congr e.toEquiv, hn] at eq
    exact eq
  · intro h V inst de G hp
    let f : ULift.{u} V ≃ V := Equiv.ulift
    let H := G.comap f
    let e : G ≃g H := (SimpleGraph.Iso.comap f G).symm
    have hne : ∀ v, ∃ w, H.Adj v w := by
      intro v
      apply (H.degree_pos_iff_exists_adj v).mp
      rw [← e.symm.degree_eq v, ← nb_degree]
      exact Nat.pos_of_ne_zero (hp _)
    rw [same_index e, same_gap e]
    exact h _ _ H (Fintype.card_congr e.symm.toEquiv) hne

end Sub.S3350s1
