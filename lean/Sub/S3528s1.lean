import Mathlib
import Audit.A3528
import Audit.A3528s1

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3528s1

private def transportGraph {V W : Type} (e : V ≃ W) (X : SimpleGraph V) : SimpleGraph W where
  Adj u v := X.Adj (e.symm u) (e.symm v)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => X.loopless.irrefl _ h⟩

private def transportIso {V W : Type} (e : V ≃ W) (X : SimpleGraph V) :
    X ≃g transportGraph e X where
  toEquiv := e
  map_rel_iff' := by
    intro u v
    change X.Adj (e.symm (e u)) (e.symm (e v)) ↔ X.Adj u v
    simp only [Equiv.symm_apply_apply]

private theorem walk_length_map {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G →g H) {u v : V} (p : G.Walk u v) : (p.map f).length = p.length := by
  induction p with
  | nil => rfl
  | cons _ _ ih => exact congrArg Nat.succ ih

private theorem transportGraph_connected {V W : Type} (e : V ≃ W) (X : SimpleGraph V)
    (h : X.Connected) : (transportGraph e X).Connected :=
  { preconnected := fun u v => by
      obtain ⟨p⟩ := h.preconnected (e.symm u) (e.symm v)
      have hreach : (transportGraph e X).Reachable (e (e.symm u)) (e (e.symm v)) :=
        ⟨p.map (transportIso e X).toHom⟩
      rw [e.apply_symm_apply, e.apply_symm_apply] at hreach
      exact hreach
    nonempty := by
      obtain ⟨v⟩ := h.nonempty
      exact ⟨e v⟩ }

private theorem transportGraph_dist {V W : Type} (e : V ≃ W) (X : SimpleGraph V)
    (hconn : X.Connected) (u v : V) :
    (transportGraph e X).dist (e u) (e v) = X.dist u v := by
  have hconn' := transportGraph_connected e X hconn
  apply le_antisymm
  · obtain ⟨p, hp⟩ := (hconn.preconnected u v).exists_walk_length_eq_dist
    have hle : (transportGraph e X).dist (e u) (e v) ≤ (p.map (transportIso e X).toHom).length :=
      SimpleGraph.dist_le _
    rw [walk_length_map, hp] at hle
    exact hle
  · obtain ⟨q, hq⟩ := (hconn'.preconnected (e u) (e v)).exists_walk_length_eq_dist
    have hle : X.dist (e.symm (e u)) (e.symm (e v)) ≤
        (q.map (transportIso e X).symm.toHom).length :=
      SimpleGraph.dist_le _
    rw [e.symm_apply_apply, e.symm_apply_apply, walk_length_map, hq] at hle
    exact hle

private theorem finset_filter_card_eq_nat_card {V : Type} [Fintype V] (p : V → Prop)
    (dp : DecidablePred p) :
    (@Finset.filter V p dp Finset.univ).card = Nat.card {w : V // p w} := by
  letI : DecidablePred p := dp
  rw [← Fintype.card_coe, Nat.card_eq_fintype_card]
  exact Fintype.card_congr
    { toFun := fun x => ⟨x.1, (Finset.mem_filter.mp x.2).2⟩
      invFun := fun x => ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩⟩
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }

private theorem isDR_to_isDRW {n d : ℕ} {G : SimpleGraph (Fin n)} {b c : ℕ → ℕ}
    (h : Audit.A3528.IsDistanceRegular G d b c) :
    Audit.A3528s1.IsDistanceRegularWith (Fin n) G d b c := by
  rcases h with ⟨hconn, ⟨hle, hex⟩, hb, hc⟩
  refine ⟨hconn, hle, hex, ?_, ?_⟩
  · intro i hi u v huv
    rw [← hb i (Nat.le_of_lt hi) u v huv]
    exact (finset_filter_card_eq_nat_card _ _).symm
  · intro i h1 hi u v huv
    rw [← hc i h1 hi u v huv]
    exact (finset_filter_card_eq_nat_card _ _).symm

private theorem isDRW_to_isDR {V : Type} [Fintype V] {X : SimpleGraph V} {d : ℕ} {b c : ℕ → ℕ}
    (h : Audit.A3528s1.IsDistanceRegularWith V X d b c) :
    Audit.A3528.IsDistanceRegular X d (fun i => if i = d then 0 else b i) c := by
  classical
  rcases h with ⟨hconn, hle, hex, hb, hc⟩
  refine ⟨hconn, ⟨hle, hex⟩, ?_, ?_⟩
  · intro i hi u v huv
    rw [finset_filter_card_eq_nat_card _ _]
    by_cases hid : i = d
    · simp only [if_pos hid]
      apply Nat.eq_zero_of_not_pos
      intro hpos
      rw [Nat.card_eq_fintype_card] at hpos
      obtain ⟨⟨w, _, hw⟩⟩ := Fintype.card_pos_iff.mp hpos
      have hlew := hle u w
      omega
    · simp only [if_neg hid]
      exact hb i (Nat.lt_of_le_of_ne hi hid) u v huv
  · intro i h1 hid u v huv
    rw [finset_filter_card_eq_nat_card _ _]
    exact hc i h1 hid u v huv

private theorem isDRW_transport {V W : Type} [Fintype V] [Fintype W] (e : V ≃ W)
    {X : SimpleGraph V} {d : ℕ} {b c : ℕ → ℕ}
    (h : Audit.A3528s1.IsDistanceRegularWith V X d b c) :
    Audit.A3528s1.IsDistanceRegularWith W (transportGraph e X) d b c := by
  rcases h with ⟨hconn, hle, ⟨u₀, v₀, hdist₀⟩, hb, hc⟩
  refine ⟨transportGraph_connected e X hconn, ?_, ?_, ?_, ?_⟩
  · intro u v
    have h1 := transportGraph_dist e X hconn (e.symm u) (e.symm v)
    rw [e.apply_symm_apply, e.apply_symm_apply] at h1
    rw [h1]
    exact hle _ _
  · exact ⟨e u₀, e v₀, by rw [transportGraph_dist e X hconn, hdist₀]⟩
  · intro i hi u v huv
    have h1 := transportGraph_dist e X hconn (e.symm u) (e.symm v)
    rw [e.apply_symm_apply, e.apply_symm_apply] at h1
    rw [h1] at huv
    rw [← hb i hi (e.symm u) (e.symm v) huv]
    refine Nat.card_congr ?_
    exact
      { toFun := fun ⟨w, hadj, hd⟩ =>
          ⟨e.symm w, hadj, by
            have h2 := transportGraph_dist e X hconn (e.symm u) (e.symm w)
            rw [e.apply_symm_apply, e.apply_symm_apply] at h2
            rw [← h2]; exact hd⟩
        invFun := fun ⟨w, hadj, hd⟩ =>
          ⟨e w, by change X.Adj (e.symm v) (e.symm (e w)); rw [e.symm_apply_apply]; exact hadj, by
            have h2 := transportGraph_dist e X hconn (e.symm u) w
            rw [e.apply_symm_apply] at h2
            rw [h2]; exact hd⟩
        left_inv := fun ⟨w, _, _⟩ => Subtype.ext (e.apply_symm_apply w)
        right_inv := fun ⟨w, _, _⟩ => Subtype.ext (e.symm_apply_apply w) }
  · intro i h1 hi u v huv
    have hd := transportGraph_dist e X hconn (e.symm u) (e.symm v)
    rw [e.apply_symm_apply, e.apply_symm_apply] at hd
    rw [hd] at huv
    rw [← hc i h1 hi (e.symm u) (e.symm v) huv]
    refine Nat.card_congr ?_
    exact
      { toFun := fun ⟨w, hadj, hdw⟩ =>
          ⟨e.symm w, hadj, by
            have h2 := transportGraph_dist e X hconn (e.symm u) (e.symm w)
            rw [e.apply_symm_apply, e.apply_symm_apply] at h2
            rw [← h2]; exact hdw⟩
        invFun := fun ⟨w, hadj, hdw⟩ =>
          ⟨e w, by change X.Adj (e.symm v) (e.symm (e w)); rw [e.symm_apply_apply]; exact hadj, by
            have h2 := transportGraph_dist e X hconn (e.symm u) w
            rw [e.apply_symm_apply] at h2
            rw [h2]; exact hdw⟩
        left_inv := fun ⟨w, _, _⟩ => Subtype.ext (e.apply_symm_apply w)
        right_inv := fun ⟨w, _, _⟩ => Subtype.ext (e.symm_apply_apply w) }

private theorem dist_reg_d1_b1_lt_b0 {n : ℕ} {G : SimpleGraph (Fin n)} {b c : ℕ → ℕ}
    (hdr : Audit.A3528.IsDistanceRegular G 1 b c) : b 1 < b 0 := by
  classical
  rcases hdr with ⟨hconn, ⟨hle, u, v, huv⟩, hb, _⟩
  have hb1 : b 1 = 0 := by
    have hspec := hb 1 le_rfl u v huv
    rw [← hspec]
    apply Nat.eq_zero_of_not_pos
    intro hpos
    obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
    have hw' := (Finset.mem_filter.mp hw).2
    have hlew := hle u w
    omega
  have hadj : G.Adj u v := by
    obtain ⟨p, hp⟩ := (hconn.preconnected u v).exists_walk_length_eq_dist
    rw [huv] at hp
    cases p with
    | nil => cases hp
    | cons h q =>
      cases q with
      | nil => exact h
      | cons _ _ => cases hp
  have hb0 : 0 < b 0 := by
    have hspec := hb 0 (Nat.zero_le 1) u u SimpleGraph.dist_self
    rw [← hspec]
    exact Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hadj, huv⟩⟩
  omega

theorem solution : Audit.A3528.claim_1 ↔ Audit.A3528s1.claim_1 := by
  constructor
  · intro h V _ X d b c hdr
    by_cases hd0 : d = 0
    · subst hd0
      exact ⟨fun hlt => by omega, fun _ _ hlt => by omega, fun hlt => by omega,
        fun hlt => by omega, fun _ _ hle => by omega, fun hlt => by omega⟩
    · have hd1 : 1 ≤ d := by omega
      let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
      have hdr' : Audit.A3528.IsDistanceRegular (transportGraph e X) d
          (fun i => if i = d then 0 else b i) c :=
        isDRW_to_isDR (isDRW_transport e hdr)
      rcases h (Fintype.card V) d (transportGraph e X)
          (fun i => if i = d then 0 else b i) c hd1 hdr' with
        ⟨h1, h2, h3, h4, h5, h6⟩
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro hlt
        simp only [if_neg (by omega : (1 : ℕ) ≠ d), if_neg (by omega : (0 : ℕ) ≠ d)] at h1
        exact h1
      · intro i hi1 hilt
        have hi := h2 i hi1 hilt
        simp only [if_neg (by omega : i + 1 ≠ d), if_neg (by omega : i ≠ d)] at hi
        exact hi
      · intro _
        simp only [if_neg (by omega : d - 1 ≠ d)] at h3
        exact h3
      · intro _
        exact h4
      · intro i hi1 hle
        exact h5 i hi1 (by omega)
      · intro _
        simp only [if_neg (by omega : (0 : ℕ) ≠ d)] at h6
        exact h6
  · intro h n d G b c hd hdr
    rcases h (Fin n) G d b c (isDR_to_isDRW hdr) with ⟨h1, h2, h3, h4, h5, h6⟩
    refine ⟨?_, h2, h3 (by omega), h4 (by omega), ?_, h6 (by omega)⟩
    · by_cases hd1 : 1 < d
      · exact h1 hd1
      · have hdeq : d = 1 := by omega
        subst hdeq
        exact dist_reg_d1_b1_lt_b0 hdr
    · intro i hi1 hid
      exact h5 i hi1 (by omega)

end Sub.S3528s1
