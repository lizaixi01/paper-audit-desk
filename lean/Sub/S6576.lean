import Audit.A4337
import Audit.A4337s20

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S6576

open scoped Classical

private lemma walk_iff_reachable {V : Type} (G : SimpleGraph V) (u v : V) :
    Audit.A4337.Walk G.Adj u v ↔ G.Reachable u v := by
  constructor
  · intro w
    induction w with
    | refl => exact SimpleGraph.Reachable.refl u
    | @step a b _ hab ih => exact ih.trans (SimpleGraph.Adj.reachable hab)
  · rintro ⟨p⟩
    induction p with
    | nil => exact Audit.A4337.Walk.refl
    | @cons a b c hab _ ih =>
      have h1 : Audit.A4337.Walk G.Adj a b := Audit.A4337.Walk.step Audit.A4337.Walk.refl hab
      have htrans : ∀ {x y z : V}, Audit.A4337.Walk G.Adj x y →
          Audit.A4337.Walk G.Adj y z → Audit.A4337.Walk G.Adj x z := by
        intro x y z p1 p2
        induction p2 with
        | refl => exact p1
        | step _ h ih2 => exact Audit.A4337.Walk.step ih2 h
      exact htrans h1 ih

private lemma simpleConnected_iff {V : Type} (G : SimpleGraph V) :
    Audit.A4337.SimpleConnected G.Adj ↔ G.Connected := by
  constructor
  · rintro ⟨_, _, hne, hwalk⟩
    exact ⟨fun u v => (walk_iff_reachable G u v).mp (hwalk u v)⟩
  · intro hconn
    refine ⟨fun v h => G.ne_of_adj h rfl, fun _ _ h => h.symm, hconn.nonempty, fun u v => ?_⟩
    exact (walk_iff_reachable G u v).mpr (hconn u v)

private lemma onConnected_iff_onhReachable {V : Type} (G : SimpleGraph V) (u v : V) :
    Audit.A4337.onConnected G.Adj u v ↔ (Audit.A4337s20.onhGraph G).Reachable u v := by
  constructor
  · intro w
    unfold Audit.A4337.onConnected at w
    induction w with
    | refl => exact SimpleGraph.Reachable.refl u
    | @step a b _ hab ih =>
      by_cases hEq : a = b
      · rwa [← hEq]
      · exact ih.trans (SimpleGraph.Adj.reachable ⟨hEq, hab⟩)
  · rintro ⟨p⟩
    induction p with
    | nil => exact Audit.A4337.Walk.refl
    | @cons a b c hab _ ih =>
      have h1 : Audit.A4337.onConnected G.Adj a b :=
        Audit.A4337.Walk.step Audit.A4337.Walk.refl hab.2
      have htrans : ∀ {x y z : V}, Audit.A4337.onConnected G.Adj x y →
          Audit.A4337.onConnected G.Adj y z → Audit.A4337.onConnected G.Adj x z := by
        intro x y z p1 p2
        induction p2 with
        | refl => exact p1
        | step _ h ih2 => exact Audit.A4337.Walk.step ih2 h
      exact htrans h1 ih

private lemma bipartition_unique_up_to_not {V : Type} (G : SimpleGraph V)
    (hconn : G.Connected) {c₁ c₂ : V → Bool}
    (hc1 : Audit.A4337s20.IsBipartition G c₁) (hc2 : Audit.A4337s20.IsBipartition G c₂) :
    (∀ v : V, c₁ v = c₂ v) ∨ (∀ v : V, c₁ v = !(c₂ v)) := by
  obtain ⟨v₀⟩ := hconn.nonempty
  have hstep : ∀ {u v : V}, G.Adj u v →
      ((c₁ u = c₂ u → c₁ v = c₂ v) ∧ (c₁ u = !(c₂ u) → c₁ v = !(c₂ v))) := by
    intro u v huv
    have h1 := hc1 u v huv
    have h2 := hc2 u v huv
    cases hcu1 : c₁ u <;> cases hcv1 : c₁ v <;> cases hcu2 : c₂ u <;> cases hcv2 : c₂ v <;> simp_all
  by_cases h0 : c₁ v₀ = c₂ v₀
  · left
    intro v
    have hw : Audit.A4337.Walk G.Adj v₀ v := (walk_iff_reachable G v₀ v).mpr (hconn v₀ v)
    induction hw with
    | refl => exact h0
    | step _ huv ih => exact (hstep huv).1 ih
  · right
    have h0' : c₁ v₀ = !(c₂ v₀) := by cases h1 : c₁ v₀ <;> cases h2 : c₂ v₀ <;> simp_all
    intro v
    have hw : Audit.A4337.Walk G.Adj v₀ v := (walk_iff_reachable G v₀ v).mpr (hconn v₀ v)
    induction hw with
    | refl => exact h0'
    | step _ huv ih => exact (hstep huv).2 ih

private lemma onhReachable_iso {V₁ V₂ : Type} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (e : G₁ ≃g G₂) (u v : V₁) :
    (Audit.A4337s20.onhGraph G₁).Reachable u v ↔
      (Audit.A4337s20.onhGraph G₂).Reachable (e u) (e v) := by
  let eo : Audit.A4337s20.onhGraph G₁ ≃g Audit.A4337s20.onhGraph G₂ :=
    { toEquiv := e.toEquiv
      map_rel_iff' := by
        intro a b
        simp only [Audit.A4337s20.onhGraph, Equiv.toFun_as_coe]
        constructor
        · rintro ⟨hne, x, hxa, hxb⟩
          refine ⟨fun h => hne (congrArg e h), e.symm x, ?_, ?_⟩
          · exact e.map_rel_iff.mp (by simpa using hxa)
          · exact e.map_rel_iff.mp (by simpa using hxb)
        · rintro ⟨hne, x, hxa, hxb⟩
          refine ⟨fun h => hne (e.injective h), e x, e.map_rel_iff.mpr hxa, e.map_rel_iff.mpr hxb⟩ }
  constructor
  · intro hr
    exact hr.map eo.toHom
  · intro hr
    have hr' := hr.map eo.symm.toHom
    change (Audit.A4337s20.onhGraph G₁).Reachable (e.symm (e u)) (e.symm (e v)) at hr'
    rwa [e.symm_apply_apply, e.symm_apply_apply] at hr'

theorem solution : Audit.A4337.claim_20 ↔ Audit.A4337s20.claim_1 := by
  constructor
  · intro h V instF G c hconn hc
    letI : Fintype V := instF
    let n : ℕ := Fintype.card V
    let e : V ≃ Fin n := Fintype.equivFin V
    let G' : SimpleGraph (Fin n) := SimpleGraph.comap e.symm G
    let hIso : G ≃g G' :=
      { toEquiv := e
        map_rel_iff' := by intro a b; simp [G'] }
    have hconn' : G'.Connected := by
      rw [SimpleGraph.connected_iff_exists_forall_reachable] at hconn ⊢
      obtain ⟨v₀, hv₀⟩ := hconn
      refine ⟨e v₀, fun w => ?_⟩
      simpa [hIso] using (hv₀ (e.symm w)).map hIso.toHom
    have hbip' : Audit.A4337.Bipartite G'.Adj :=
      ⟨fun w => c (e.symm w), fun x y hxy => hc (e.symm x) (e.symm y) hxy⟩
    obtain ⟨c', hsurj', hc', hiff'⟩ := h n G'.Adj ((simpleConnected_iff G').mpr hconn') hbip'
    let c1 : V → Bool := fun v => c' (e v)
    have hc1 : Audit.A4337s20.IsBipartition G c1 := fun u v huv =>
      hc' (e u) (e v) (hIso.map_rel_iff.mpr huv)
    have hsurj1 : Function.Surjective c1 := fun b => by
      obtain ⟨w, hw⟩ := hsurj' b
      exact ⟨e.symm w, by simpa [c1] using hw⟩
    have hiff1 : ∀ u v : V, (Audit.A4337s20.onhGraph G).Reachable u v ↔ c1 u = c1 v := by
      intro u v
      rw [onhReachable_iso hIso u v, ← onConnected_iff_onhReachable G']
      exact hiff' (e u) (e v)
    rcases bipartition_unique_up_to_not G hconn hc hc1 with hsame | hflip
    · refine ⟨?_, ?_, fun u v => ?_⟩
      · obtain ⟨u, hu⟩ := hsurj1 false
        exact ⟨u, (hsame u).trans hu⟩
      · obtain ⟨v, hv⟩ := hsurj1 true
        exact ⟨v, (hsame v).trans hv⟩
      · rw [hsame u, hsame v]
        exact hiff1 u v
    · refine ⟨?_, ?_, fun u v => ?_⟩
      · obtain ⟨u, hu⟩ := hsurj1 true
        exact ⟨u, by rw [hflip u, hu]; rfl⟩
      · obtain ⟨v, hv⟩ := hsurj1 false
        exact ⟨v, by rw [hflip v, hv]; rfl⟩
      · rw [hflip u, hflip v, Bool.not_inj_iff]
        exact hiff1 u v
  · intro h n R hconn ⟨c, hc⟩
    let G : SimpleGraph (Fin n) :=
      { Adj := R
        symm := ⟨hconn.2.1⟩
        loopless := ⟨hconn.1⟩ }
    obtain ⟨⟨u0, hu0⟩, ⟨u1, hu1⟩, hiff⟩ := h (Fin n) G c ((simpleConnected_iff G).mp hconn) hc
    refine ⟨c, ?_, hc, fun x y => ?_⟩
    · intro b
      cases b
      · exact ⟨u0, hu0⟩
      · exact ⟨u1, hu1⟩
    · rw [onConnected_iff_onhReachable G]
      exact hiff x y

end Sub.S6576
