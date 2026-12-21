import Mathlib
import Audit.A3560
import Audit.A3560s3

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3560s3

theorem solution : Audit.A3560.claim_3 ↔ Audit.A3560s3.claim_1 := by
  have hcard_eq : ∀ {E : Type} [Fintype E] {P Q : E → Prop} [DecidablePred P] [DecidablePred Q],
      (∀ e, P e ↔ Q e) → (Finset.univ.filter P).card = (Finset.univ.filter Q).card := by
    intro E _ P Q _ _ hPQ
    refine Finset.card_bij (fun e _ => e) ?_ (fun _ _ _ _ h => h) ?_
    · intro e he
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ e, (hPQ e).mp (Finset.mem_filter.mp he).2⟩
    · intro e he
      exact ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ e, (hPQ e).mpr (Finset.mem_filter.mp he).2⟩, rfl⟩
  have hlap_G : ∀ {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
      (G : Audit.A3560.Multigraph V E) (adj : V → V → ℕ),
      (∀ u w : V, (Finset.univ.filter fun e : E =>
        (G.src e = u ∧ G.dst e = w) ∨ (G.src e = w ∧ G.dst e = u)).card = adj u w) →
      ∀ (g : V → ℤ) (v : V),
        Audit.A3560.lapInt G g v = ∑ w : V, (adj v w : ℤ) * (g v - g w) := by
    intro V E _ _ _ _ G adj hadj g v
    have hpt : ∀ e : E,
        (if G.src e = v then g v - g (G.dst e)
         else if G.dst e = v then g v - g (G.src e) else 0) =
        ∑ w : V,
          if (G.src e = v ∧ G.dst e = w) ∨ (G.src e = w ∧ G.dst e = v) then g v - g w else 0 := by
      intro e
      by_cases hs : G.src e = v
      · have hd : G.dst e ≠ v := fun h => G.loopless e (hs.trans h.symm)
        rw [if_pos hs, Finset.sum_eq_single_of_mem (G.dst e) (Finset.mem_univ _)]
        · exact (if_pos (Or.inl ⟨hs, rfl⟩)).symm
        · intro w _ hw
          refine if_neg fun h => ?_
          rcases h with ⟨_, h2⟩ | ⟨_, h2⟩
          · exact hw h2.symm
          · exact hd h2
      · rw [if_neg hs]
        by_cases hd : G.dst e = v
        · rw [if_pos hd, Finset.sum_eq_single_of_mem (G.src e) (Finset.mem_univ _)]
          · exact (if_pos (Or.inr ⟨rfl, hd⟩)).symm
          · intro w _ hw
            refine if_neg fun h => ?_
            rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
            · exact hs h1
            · exact hw h1.symm
        · rw [if_neg hd]
          refine (Finset.sum_eq_zero fun w _ => if_neg fun h => ?_).symm
          rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact hs h1
          · exact hd h2
    calc Audit.A3560.lapInt G g v
        = ∑ e : E, ∑ w : V,
            if (G.src e = v ∧ G.dst e = w) ∨ (G.src e = w ∧ G.dst e = v) then g v - g w else 0 :=
          Finset.sum_congr rfl (fun e _ => hpt e)
      _ = ∑ w : V, ∑ e : E,
            if (G.src e = v ∧ G.dst e = w) ∨ (G.src e = w ∧ G.dst e = v) then g v - g w else 0 :=
          Finset.sum_comm
      _ = ∑ w : V, (adj v w : ℤ) * (g v - g w) := by
          refine Finset.sum_congr rfl (fun w _ => ?_)
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          exact congr_arg (fun k : ℕ => (k : ℤ) * (g v - g w))
            ((hcard_eq fun _ => Iff.rfl).trans (hadj v w))
  constructor
  · intro h V hFV adj hsym hloop hconn f hne
    letI : Fintype V := hFV
    letI : DecidableEq V := Classical.decEq V
    obtain ⟨v₀⟩ := hconn.nonempty
    let n : ℕ := Fintype.card V
    let ev : V ≃ Fin n := Fintype.equivFin V
    let adj' : Fin n → Fin n → ℕ := fun i j => adj (ev.symm i) (ev.symm j)
    have hsym' : ∀ i j : Fin n, adj' i j = adj' j i := fun i j => hsym (ev.symm i) (ev.symm j)
    have hloop' : ∀ i : Fin n, adj' i i = 0 := fun i => hloop (ev.symm i)
    let E : Type := Σ p : {p : Fin n × Fin n // p.1 < p.2}, Fin (adj' p.1.1 p.1.2)
    letI : DecidableEq E := Classical.decEq E
    let G : Audit.A3560.Multigraph (Fin n) E :=
      { src := fun e => e.1.1.1
        dst := fun e => e.1.1.2
        loopless := fun e => ne_of_lt e.1.2
        nonempty := ⟨ev v₀⟩
        connected := by
          intro i j
          rcases hconn.preconnected (ev.symm i) (ev.symm j) with ⟨p⟩
          have hwalk : ∀ {x y : V},
              (SimpleGraph.fromRel (fun u v => adj u v > 0)).Walk x y →
              Relation.ReflTransGen
                (fun a b : Fin n =>
                  ∃ e : E, (e.1.1.1 = a ∧ e.1.1.2 = b) ∨ (e.1.1.1 = b ∧ e.1.1.2 = a))
                (ev x) (ev y) := by
            intro x y w
            induction w with
            | nil => exact Relation.ReflTransGen.refl
            | @cons a b c hadj _ ih =>
              rw [SimpleGraph.fromRel_adj] at hadj
              have hpos : 0 < adj a b := by
                rcases hadj.2 with h1 | h2
                · exact h1
                · rw [hsym a b]; exact h2
              have hne_ev : ev a ≠ ev b := fun heq => hadj.1 (ev.injective heq)
              have hstep : ∃ e : E,
                  (e.1.1.1 = ev a ∧ e.1.1.2 = ev b) ∨ (e.1.1.1 = ev b ∧ e.1.1.2 = ev a) := by
                rcases lt_or_gt_of_ne hne_ev with hlt | hgt
                · have hpos' : 0 < adj' (ev a) (ev b) := by
                    change 0 < adj (ev.symm (ev a)) (ev.symm (ev b))
                    rw [ev.symm_apply_apply, ev.symm_apply_apply]
                    exact hpos
                  exact ⟨⟨⟨(ev a, ev b), hlt⟩, ⟨0, hpos'⟩⟩, Or.inl ⟨rfl, rfl⟩⟩
                · have hpos' : 0 < adj' (ev b) (ev a) := by
                    change 0 < adj (ev.symm (ev b)) (ev.symm (ev a))
                    rw [ev.symm_apply_apply, ev.symm_apply_apply, hsym]
                    exact hpos
                  exact ⟨⟨⟨(ev b, ev a), hgt⟩, ⟨0, hpos'⟩⟩, Or.inr ⟨rfl, rfl⟩⟩
              exact Relation.ReflTransGen.head hstep ih
          have hw := hwalk p
          rw [ev.apply_symm_apply, ev.apply_symm_apply] at hw
          exact hw }
    have hadj_eq : ∀ i j : Fin n,
        (Finset.univ.filter fun e : E =>
          (G.src e = i ∧ G.dst e = j) ∨ (G.src e = j ∧ G.dst e = i)).card = adj' i j := by
      intro i j
      rw [Finset.card_eq_sum_ones, Finset.sum_filter, Fintype.sum_sigma]
      have hinner : ∀ p : {p : Fin n × Fin n // p.1 < p.2},
          (∑ _k : Fin (adj' p.1.1 p.1.2),
            if (p.1.1 = i ∧ p.1.2 = j) ∨ (p.1.1 = j ∧ p.1.2 = i) then (1 : ℕ) else 0) =
          if (p.1.1 = i ∧ p.1.2 = j) ∨ (p.1.1 = j ∧ p.1.2 = i) then adj' p.1.1 p.1.2 else 0 := by
        intro p
        by_cases hp : (p.1.1 = i ∧ p.1.2 = j) ∨ (p.1.1 = j ∧ p.1.2 = i)
        · rw [if_pos hp, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one, if_pos hp]
        · rw [if_neg hp, Finset.sum_const_zero, if_neg hp]
      have hsum1 : (∑ p : {p : Fin n × Fin n // p.1 < p.2},
          ∑ k : Fin (adj' p.1.1 p.1.2),
            if (G.src ⟨p, k⟩ = i ∧ G.dst ⟨p, k⟩ = j) ∨ (G.src ⟨p, k⟩ = j ∧ G.dst ⟨p, k⟩ = i) then 1 else 0) =
          ∑ p : {p : Fin n × Fin n // p.1 < p.2},
            if (p.1.1 = i ∧ p.1.2 = j) ∨ (p.1.1 = j ∧ p.1.2 = i) then adj' p.1.1 p.1.2 else 0 :=
        Finset.sum_congr rfl (fun p _ => hinner p)
      rw [hsum1]
      have hsub : (∑ p : {p : Fin n × Fin n // p.1 < p.2},
            if (p.1.1 = i ∧ p.1.2 = j) ∨ (p.1.1 = j ∧ p.1.2 = i) then adj' p.1.1 p.1.2 else 0) =
          ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2),
            if (p.1 = i ∧ p.2 = j) ∨ (p.1 = j ∧ p.2 = i) then adj' p.1 p.2 else 0 := by
        refine Finset.sum_bij (fun p _ => p.1)
          (fun p _ => Finset.mem_filter.mpr ⟨Finset.mem_univ p.1, p.2⟩)
          (fun _ _ _ _ hp => Subtype.ext hp)
          (fun p hp => ⟨⟨p, (Finset.mem_filter.mp hp).2⟩, Finset.mem_univ _, rfl⟩)
          (fun _ _ => rfl)
      rw [hsub, Finset.sum_filter]
      rcases lt_trichotomy i j with hlt | heq | hgt
      · rw [Finset.sum_eq_single_of_mem (i, j) (Finset.mem_univ _)]
        · rw [if_pos hlt, if_pos (Or.inl ⟨rfl, rfl⟩)]
        · intro p _ hp
          by_cases hltp : p.1 < p.2
          · rw [if_pos hltp]
            refine if_neg fun hor => ?_
            rcases hor with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact hp (Prod.ext h1 h2)
            · exact lt_asymm hlt (by rw [← h1, ← h2]; exact hltp)
          · exact if_neg hltp
      · rw [heq, hloop' j]
        refine Finset.sum_eq_zero fun p _ => ?_
        by_cases hltp : p.1 < p.2
        · rw [if_pos hltp]
          refine if_neg fun hor => ?_
          rcases hor with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact ne_of_lt hltp (h1.trans h2.symm)
          · exact ne_of_lt hltp (h1.trans h2.symm)
        · exact if_neg hltp
      · rw [Finset.sum_eq_single_of_mem (j, i) (Finset.mem_univ _)]
        · rw [if_pos hgt, if_pos (Or.inr ⟨rfl, rfl⟩)]
          exact hsym' j i
        · intro p _ hp
          by_cases hltp : p.1 < p.2
          · rw [if_pos hltp]
            refine if_neg fun hor => ?_
            rcases hor with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact lt_asymm hgt (by rw [← h1, ← h2]; exact hltp)
            · exact hp (Prod.ext h1 h2)
          · exact if_neg hltp
    have hDelta : ∀ v : V,
        Audit.A3560s3.Delta_v adj f v = Audit.A3560.lapInt G (fun i => f (ev.symm i)) (ev v) := by
      intro v
      rw [hlap_G G adj' hadj_eq]
      simp only [Audit.A3560s3.Delta_v]
      refine Finset.sum_bij (fun w _ => ev w)
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ hw => ev.injective hw)
        (fun j _ => ⟨ev.symm j, Finset.mem_univ _, ev.apply_symm_apply j⟩)
        (fun w _ => ?_)
      change (adj v w : ℤ) * (f v - f w) =
        (adj (ev.symm (ev v)) (ev.symm (ev w)) : ℤ) * (f (ev.symm (ev v)) - f (ev.symm (ev w)))
      rw [ev.symm_apply_apply, ev.symm_apply_apply]
    have hne' : ∃ i j : Fin n, f (ev.symm i) ≠ f (ev.symm j) := by
      obtain ⟨u, w, huw⟩ := hne
      exact ⟨ev u, ev w, by rw [ev.symm_apply_apply, ev.symm_apply_apply]; exact huw⟩
    obtain ⟨⟨vmax, hmax1, hmax2⟩, ⟨vmin, hmin1, hmin2⟩⟩ := h (Fin n) E G (fun i => f (ev.symm i)) hne'
    refine ⟨⟨ev.symm vmax, fun w => ?_, ?_⟩, ⟨ev.symm vmin, fun w => ?_, ?_⟩⟩
    · have hw := hmax1 (ev w); rw [ev.symm_apply_apply] at hw; exact hw
    · rw [hDelta, ev.apply_symm_apply]; exact hmax2
    · have hw := hmin1 (ev w); rw [ev.symm_apply_apply] at hw; exact hw
    · rw [hDelta, ev.apply_symm_apply]; exact hmin2
  · intro h V E hFV hDV hFE hDE G f hne
    letI : Fintype V := hFV
    letI : DecidableEq V := hDV
    letI : Fintype E := hFE
    letI : DecidableEq E := hDE
    let adj : ULift V → ULift V → ℕ := fun u w =>
      (Finset.univ.filter fun e : E =>
        (G.src e = u.down ∧ G.dst e = w.down) ∨ (G.src e = w.down ∧ G.dst e = u.down)).card
    have hsym : ∀ u w : ULift V, adj u w = adj w u :=
      fun _ _ => hcard_eq fun _ => or_comm
    have hloop : ∀ u : ULift V, adj u u = 0 := by
      intro u
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro e _ he
      rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact G.loopless e (h1.trans h2.symm)
      · exact G.loopless e (h1.trans h2.symm)
    have hconn : Audit.A3560s3.IsConnected adj :=
      { nonempty := ⟨ULift.up (Classical.choice G.nonempty)⟩
        preconnected := by
          intro u w
          have hind : ∀ {x y : V},
              Relation.ReflTransGen
                (fun a b : V => ∃ e : E, (G.src e = a ∧ G.dst e = b) ∨ (G.src e = b ∧ G.dst e = a))
                x y →
              (SimpleGraph.fromRel (fun a b : ULift V => adj a b > 0)).Reachable
                (ULift.up x) (ULift.up y) := by
            intro x y hxy
            induction hxy with
            | refl => exact SimpleGraph.Reachable.refl (ULift.up x)
            | @tail b c _ hstep ih =>
              obtain ⟨e, he⟩ := hstep
              have hne_bc : b ≠ c := by
                rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
                · intro hbc; exact G.loopless e (by rw [h1, h2, hbc])
                · intro hbc; exact G.loopless e (by rw [h1, h2, hbc])
              have hpos : adj (ULift.up b) (ULift.up c) > 0 :=
                Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ e, he⟩⟩
              have hadj : (SimpleGraph.fromRel (fun a b : ULift V => adj a b > 0)).Adj
                  (ULift.up b) (ULift.up c) :=
                ⟨fun heq => hne_bc (congr_arg ULift.down heq), Or.inl hpos⟩
              exact ih.trans hadj.reachable
          exact hind (G.connected u.down w.down) }
    have hDelta : ∀ v : V,
        Audit.A3560s3.Delta_v adj (fun u => f u.down) (ULift.up v) = Audit.A3560.lapInt G f v := by
      intro v
      rw [hlap_G G (fun x y => adj (ULift.up x) (ULift.up y)) (fun _ _ => hcard_eq fun _ => Iff.rfl)]
      simp only [Audit.A3560s3.Delta_v]
      refine Finset.sum_bij (fun w _ => w.down)
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ hw => ULift.ext hw)
        (fun w _ => ⟨ULift.up w, Finset.mem_univ _, rfl⟩)
        (fun _ _ => rfl)
    have hne' : ∃ u w : ULift V, f u.down ≠ f w.down := by
      obtain ⟨u, w, huw⟩ := hne
      exact ⟨ULift.up u, ULift.up w, huw⟩
    obtain ⟨⟨vmax, hmax1, hmax2⟩, ⟨vmin, hmin1, hmin2⟩⟩ :=
      h (ULift V) adj hsym hloop hconn (fun u => f u.down) hne'
    refine ⟨⟨vmax.down, fun w => hmax1 (ULift.up w), ?_⟩,
      ⟨vmin.down, fun w => hmin1 (ULift.up w), ?_⟩⟩
    · rw [← hDelta vmax.down]; exact hmax2
    · rw [← hDelta vmin.down]; exact hmin2

end Sub.S3560s3
