import Mathlib
import Audit.A3560
import Audit.A3560s7

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3560s7

theorem solution : Audit.A3560.claim_7 ↔ Audit.A3560s7.claim_1 := by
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
        Audit.A3560.lapInt G g v = Audit.A3560s7.lapOp adj g v := by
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
      _ = Audit.A3560s7.lapOp adj g v := by
          refine Finset.sum_congr rfl (fun w _ => ?_)
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          exact congr_arg (fun k : ℕ => (k : ℤ) * (g v - g w))
            ((hcard_eq fun _ => Iff.rfl).trans (hadj v w))
  constructor
  · intro h V hFV adj hsym hloop hconn D q
    letI : Fintype V := hFV
    letI : DecidableEq V := Classical.decEq V
    let n : ℕ := Fintype.card V
    let ev : V ≃ Fin n := Fintype.equivFin V
    let E : Type := Σ p : {p : V × V // ev p.1 < ev p.2}, Fin (adj p.1.1 p.1.2)
    letI : DecidableEq E := Classical.decEq E
    let G : Audit.A3560.Multigraph V E :=
      { src := fun e => e.1.1.1
        dst := fun e => e.1.1.2
        loopless := fun e heq => ne_of_lt e.1.2 (congr_arg ev heq)
        nonempty := ⟨q⟩
        connected := by
          intro u v
          have hrt := hconn u v
          induction hrt with
          | refl => exact Relation.ReflTransGen.refl
          | @tail b c _ hpos ih =>
            have hne_bc : b ≠ c := fun hbc => by rw [hbc, hloop c] at hpos; exact lt_irrefl 0 hpos
            have hne_ev : ev b ≠ ev c := fun heq => hne_bc (ev.injective heq)
            have hstep : ∃ e : E,
                (e.1.1.1 = b ∧ e.1.1.2 = c) ∨ (e.1.1.1 = c ∧ e.1.1.2 = b) := by
              rcases lt_or_gt_of_ne hne_ev with hlt | hgt
              · exact ⟨⟨⟨(b, c), hlt⟩, ⟨0, hpos⟩⟩, Or.inl ⟨rfl, rfl⟩⟩
              · have hpos' : 0 < adj c b := by rw [hsym c b]; exact hpos
                exact ⟨⟨⟨(c, b), hgt⟩, ⟨0, hpos'⟩⟩, Or.inr ⟨rfl, rfl⟩⟩
            exact ih.tail hstep }
    have hadj_eq : ∀ u w : V,
        (Finset.univ.filter fun e : E =>
          (G.src e = u ∧ G.dst e = w) ∨ (G.src e = w ∧ G.dst e = u)).card = adj u w := by
      intro u w
      rw [Finset.card_eq_sum_ones, Finset.sum_filter, Fintype.sum_sigma]
      have hinner : ∀ p : {p : V × V // ev p.1 < ev p.2},
          (∑ _k : Fin (adj p.1.1 p.1.2),
            if (p.1.1 = u ∧ p.1.2 = w) ∨ (p.1.1 = w ∧ p.1.2 = u) then (1 : ℕ) else 0) =
          if (p.1.1 = u ∧ p.1.2 = w) ∨ (p.1.1 = w ∧ p.1.2 = u) then adj p.1.1 p.1.2 else 0 := by
        intro p
        by_cases hp : (p.1.1 = u ∧ p.1.2 = w) ∨ (p.1.1 = w ∧ p.1.2 = u)
        · rw [if_pos hp, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one, if_pos hp]
        · rw [if_neg hp, Finset.sum_const_zero, if_neg hp]
      have hsum1 : (∑ p : {p : V × V // ev p.1 < ev p.2},
          ∑ k : Fin (adj p.1.1 p.1.2),
            if (G.src ⟨p, k⟩ = u ∧ G.dst ⟨p, k⟩ = w) ∨ (G.src ⟨p, k⟩ = w ∧ G.dst ⟨p, k⟩ = u) then 1 else 0) =
          ∑ p : {p : V × V // ev p.1 < ev p.2},
            if (p.1.1 = u ∧ p.1.2 = w) ∨ (p.1.1 = w ∧ p.1.2 = u) then adj p.1.1 p.1.2 else 0 :=
        Finset.sum_congr rfl (fun p _ => hinner p)
      rw [hsum1]
      have hsub : (∑ p : {p : V × V // ev p.1 < ev p.2},
            if (p.1.1 = u ∧ p.1.2 = w) ∨ (p.1.1 = w ∧ p.1.2 = u) then adj p.1.1 p.1.2 else 0) =
          ∑ p ∈ Finset.univ.filter (fun p : V × V => ev p.1 < ev p.2),
            if (p.1 = u ∧ p.2 = w) ∨ (p.1 = w ∧ p.2 = u) then adj p.1 p.2 else 0 := by
        refine Finset.sum_bij (fun p _ => p.1)
          (fun p _ => Finset.mem_filter.mpr ⟨Finset.mem_univ p.1, p.2⟩)
          (fun _ _ _ _ hp => Subtype.ext hp)
          (fun p hp => ⟨⟨p, (Finset.mem_filter.mp hp).2⟩, Finset.mem_univ _, rfl⟩)
          (fun _ _ => rfl)
      rw [hsub, Finset.sum_filter]
      rcases lt_trichotomy (ev u) (ev w) with hlt | heq | hgt
      · rw [Finset.sum_eq_single_of_mem (u, w) (Finset.mem_univ _)]
        · rw [if_pos hlt, if_pos (Or.inl ⟨rfl, rfl⟩)]
        · intro p _ hp
          by_cases hltp : ev p.1 < ev p.2
          · rw [if_pos hltp]
            refine if_neg fun hor => ?_
            rcases hor with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact hp (Prod.ext h1 h2)
            · exact lt_asymm hlt (by rw [← h1, ← h2]; exact hltp)
          · exact if_neg hltp
      · have huw : u = w := ev.injective heq
        rw [huw, hloop w]
        refine Finset.sum_eq_zero fun p _ => ?_
        by_cases hltp : ev p.1 < ev p.2
        · rw [if_pos hltp]
          refine if_neg fun hor => ?_
          rcases hor with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact ne_of_lt hltp (by rw [h1, h2])
          · exact ne_of_lt hltp (by rw [h1, h2])
        · exact if_neg hltp
      · rw [Finset.sum_eq_single_of_mem (w, u) (Finset.mem_univ _)]
        · rw [if_pos hgt, if_pos (Or.inr ⟨rfl, rfl⟩)]
          exact hsym w u
        · intro p _ hp
          by_cases hltp : ev p.1 < ev p.2
          · rw [if_pos hltp]
            refine if_neg fun hor => ?_
            rcases hor with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact lt_asymm hgt (by rw [← h1, ← h2]; exact hltp)
            · exact hp (Prod.ext h1 h2)
          · exact if_neg hltp
    have hlap := hlap_G G adj hadj_eq
    obtain ⟨E', ⟨f, hf⟩, hnn⟩ := h V E G q D
    exact ⟨E', ⟨f, funext fun v => by rw [Pi.sub_apply, hf v, hlap f v]⟩, hnn⟩
  · intro h V E hFV hDV hFE hDE G q D
    letI : Fintype V := hFV
    letI : DecidableEq V := hDV
    letI : Fintype E := hFE
    letI : DecidableEq E := hDE
    let adj : V → V → ℕ := fun u w =>
      (Finset.univ.filter fun e : E =>
        (G.src e = u ∧ G.dst e = w) ∨ (G.src e = w ∧ G.dst e = u)).card
    have hsym : ∀ u w : V, adj u w = adj w u := fun _ _ => hcard_eq fun _ => or_comm
    have hloop : ∀ u : V, adj u u = 0 := by
      intro u
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro e _ he
      rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact G.loopless e (h1.trans h2.symm)
      · exact G.loopless e (h1.trans h2.symm)
    have hconn : ∀ u w : V, Relation.ReflTransGen (fun a b : V => 0 < adj a b) u w := by
      intro u w
      refine Relation.ReflTransGen.mono ?_ u w (G.connected u w)
      rintro x y ⟨e, he⟩
      exact Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ e, he⟩⟩
    have hlap := hlap_G G adj (fun _ _ => hcard_eq fun _ => Iff.rfl)
    obtain ⟨E', ⟨f, hf⟩, hnn⟩ := h V adj hsym hloop hconn D q
    exact ⟨E', ⟨f, fun v => by
      have hv := congr_fun hf v
      rw [Pi.sub_apply] at hv
      rw [hv, hlap f v]⟩, hnn⟩

end Sub.S3560s7
