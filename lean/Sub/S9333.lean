import Mathlib
import Audit.A4247

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9333

open Finset
open Audit.A4247

noncomputable def lineGraph {F : Type} [Field F] (u v : F) :
    AffineSubspace F (Fin 2 → F) :=
  AffineSubspace.mk' ![v, 0] (Submodule.span F {![1, u]})

noncomputable def lineVert {F : Type} [Field F] (s : F) :
    AffineSubspace F (Fin 2 → F) :=
  AffineSubspace.mk' ![s, 0] (Submodule.span F {![0, 1]})

theorem mem_lineGraph {F : Type} [Field F] (u v : F) (p : Fin 2 → F) :
    p ∈ lineGraph u v ↔ p 1 = u * (p 0 - v) := by
  simp only [lineGraph, AffineSubspace.mem_mk', vsub_eq_sub,
    Submodule.mem_span_singleton]
  constructor
  · rintro ⟨c, hc⟩
    have h0 : c = p 0 - v := by
      have h := congrFun hc 0
      simp at h
      exact h
    have h1 := congrFun hc 1
    simp at h1
    rw [h0, mul_comm] at h1
    exact h1.symm
  · intro h
    refine ⟨p 0 - v, ?_⟩
    funext k
    fin_cases k <;> simp [h] <;> ring

theorem mem_lineVert {F : Type} [Field F] (s : F) (p : Fin 2 → F) :
    p ∈ lineVert s ↔ p 0 = s := by
  simp only [lineVert, AffineSubspace.mem_mk', vsub_eq_sub,
    Submodule.mem_span_singleton]
  constructor
  · rintro ⟨c, hc⟩
    have h := congrFun hc 0
    simp at h
    exact sub_eq_zero.mp h.symm
  · intro h
    refine ⟨p 1, ?_⟩
    funext k
    fin_cases k <;> simp [h]

theorem lineGraph_direction_finrank {F : Type} [Field F] (u v : F) :
    Module.finrank F (lineGraph u v).direction = 1 := by
  unfold lineGraph
  rw [AffineSubspace.direction_mk']
  apply finrank_span_singleton
  intro h
  have h0 := congrFun h 0
  simp at h0

theorem lineVert_direction_finrank {F : Type} [Field F] (s : F) :
    Module.finrank F (lineVert s).direction = 1 := by
  unfold lineVert
  rw [AffineSubspace.direction_mk']
  apply finrank_span_singleton
  intro h
  have h1 := congrFun h 1
  simp at h1

theorem lineGraph_inj {F : Type} [Field F] {u v u' v' : F} (hu : u ≠ 0)
    (h : lineGraph u v = lineGraph u' v') : u = u' ∧ v = v' := by
  have h1 : (![v, 0] : Fin 2 → F) ∈ lineGraph u' v' := by
    rw [← h, mem_lineGraph]
    simp
  have h2 : (![v + 1, u] : Fin 2 → F) ∈ lineGraph u' v' := by
    rw [← h, mem_lineGraph]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    ring
  rw [mem_lineGraph] at h1 h2
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at h1 h2
  have huu : u = u' := by linear_combination h2 - h1
  refine ⟨huu, ?_⟩
  rcases mul_eq_zero.mp h1.symm with h' | h'
  · rw [← huu] at h'
    exact absurd h' hu
  · exact sub_eq_zero.mp h'

theorem lineGraph_zero_eq {F : Type} [Field F] (v : F) :
    lineGraph 0 v = lineGraph (0 : F) (0 : F) := by
  ext p
  rw [mem_lineGraph, mem_lineGraph]
  simp

theorem lineVert_ne_lineGraph {F : Type} [Field F] (s u v : F) :
    lineVert s ≠ lineGraph u v := by
  intro h
  have h1 : (![s, 0] : Fin 2 → F) ∈ lineGraph u v := by
    rw [← h, mem_lineVert]
    simp
  have h2 : (![s, 1] : Fin 2 → F) ∈ lineGraph u v := by
    rw [← h, mem_lineVert]
    simp
  rw [mem_lineGraph] at h1 h2
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at h1 h2
  exact one_ne_zero (h2.trans h1.symm)

theorem lineVert_inj {F : Type} [Field F] {s s' : F}
    (h : lineVert s = lineVert s') : s = s' := by
  have h1 : (![s, 0] : Fin 2 → F) ∈ lineVert s' := by
    rw [← h, mem_lineVert]
    simp
  rw [mem_lineVert] at h1
  simpa using h1

theorem prove_claim_14 : Audit.A4247.claim_14 := by
  intro F _ _ _ A
  classical
  by_cases hAempty : A = ∅
  · refine ⟨∅, ∅, by simp, ?_, by simp [hAempty], by simp [hAempty, auditIncidences]⟩
    simp [hAempty, auditAdd, auditMul]
  set S : Finset F := auditAdd A A with hSdef
  set T : Finset F := auditMul A A with hTdef
  set P : Finset (Fin 2 → F) :=
    (S.product T).image (fun p => ![p.1, p.2]) with hPdef
  have hPcard : P.card = S.card * T.card := by
    rw [hPdef, Finset.card_image_of_injOn]
    · exact Finset.card_product S T
    · intro p _ q _ h
      have h0 := congrFun h 0
      have h1 := congrFun h 1
      simp at h0 h1
      exact Prod.ext h0 h1
  have hmemP : ∀ x y : F, x ∈ S → y ∈ T → ![x, y] ∈ P := by
    intro x y hx hy
    rw [hPdef]
    exact Finset.mem_image.mpr ⟨(x, y), Finset.mem_product.mpr ⟨hx, hy⟩, rfl⟩
  obtain ⟨c0, hc0⟩ := Finset.nonempty_of_ne_empty hAempty
  have hScard : A.card ≤ S.card := by
    have hsub : A.image (fun a => c0 + a) ⊆ S := by
      intro z hz
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hz
      rw [hSdef]
      simp only [auditAdd]
      exact Finset.mem_image.mpr ⟨(c0, a), Finset.mem_product.mpr ⟨hc0, ha⟩, rfl⟩
    calc A.card = (A.image (fun a => c0 + a)).card := by
            rw [Finset.card_image_of_injOn]
            intro a _ b _ h
            exact add_left_cancel h
      _ ≤ S.card := Finset.card_le_card hsub
  have hTcard_of_ne : ∀ c : F, c ∈ A → c ≠ 0 → A.card ≤ T.card := by
    intro c hc hc0'
    have hsub : A.image (fun a => c * a) ⊆ T := by
      intro z hz
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hz
      rw [hTdef]
      simp only [auditMul]
      exact Finset.mem_image.mpr ⟨(c, a), Finset.mem_product.mpr ⟨hc, ha⟩, rfl⟩
    calc A.card = (A.image (fun a => c * a)).card := by
            rw [Finset.card_image_of_injOn]
            intro a _ b _ h
            exact mul_left_cancel₀ hc0' h
      _ ≤ T.card := Finset.card_le_card hsub
  have hpoints_graph : ∀ u v : F, u ∈ A → v ∈ A →
      A.card ≤ (P.filter (fun p => p ∈ lineGraph u v)).card := by
    intro u v hu hv
    have hsub : A.image (fun c => ![v + c, u * c]) ⊆
        P.filter (fun p => p ∈ lineGraph u v) := by
      intro p hp
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hp
      rw [Finset.mem_filter]
      constructor
      · apply hmemP
        · rw [hSdef]
          simp only [auditAdd]
          exact Finset.mem_image.mpr ⟨(v, c), Finset.mem_product.mpr ⟨hv, hc⟩, rfl⟩
        · rw [hTdef]
          simp only [auditMul]
          exact Finset.mem_image.mpr ⟨(u, c), Finset.mem_product.mpr ⟨hu, hc⟩, rfl⟩
      · rw [mem_lineGraph]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
        ring
    calc A.card = (A.image (fun c => ![v + c, u * c])).card := by
            rw [Finset.card_image_of_injOn]
            intro a _ b _ h
            have h0 := congrFun h 0
            simp at h0
            exact h0
      _ ≤ (P.filter (fun p => p ∈ lineGraph u v)).card :=
          Finset.card_le_card hsub
  have hpoints_zero : (0 : F) ∈ A →
      A.card ≤ (P.filter (fun p => p ∈ lineGraph (0 : F) (0 : F))).card := by
    intro h0A
    have hsub : S.image (fun s => ![s, 0]) ⊆
        P.filter (fun p => p ∈ lineGraph (0 : F) (0 : F)) := by
      intro p hp
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hp
      rw [Finset.mem_filter]
      constructor
      · apply hmemP _ _ hs
        rw [hTdef]
        simp only [auditMul]
        exact Finset.mem_image.mpr
          ⟨(0, 0), Finset.mem_product.mpr ⟨h0A, h0A⟩, by simp⟩
      · rw [mem_lineGraph]
        simp
    calc A.card ≤ S.card := hScard
      _ = (S.image (fun s => ![s, 0])).card := by
            rw [Finset.card_image_of_injOn]
            intro a _ b _ h
            have h0 := congrFun h 0
            simpa using h0
      _ ≤ (P.filter (fun p => p ∈ lineGraph (0 : F) (0 : F))).card :=
          Finset.card_le_card hsub
  have hpoints_vert : ∀ s : F, s ∈ S → (∃ c ∈ A, c ≠ 0) →
      A.card ≤ (P.filter (fun p => p ∈ lineVert s)).card := by
    intro s hs ⟨c, hc, hc0'⟩
    have hsub : T.image (fun t => ![s, t]) ⊆
        P.filter (fun p => p ∈ lineVert s) := by
      intro p hp
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hp
      rw [Finset.mem_filter]
      constructor
      · exact hmemP _ _ hs ht
      · rw [mem_lineVert]
        simp
    calc A.card ≤ T.card := hTcard_of_ne c hc hc0'
      _ = (T.image (fun t => ![s, t])).card := by
            rw [Finset.card_image_of_injOn]
            intro a _ b _ h
            have h1 := congrFun h 1
            simpa using h1
      _ ≤ (P.filter (fun p => p ∈ lineVert s)).card :=
          Finset.card_le_card hsub
  have hincidences : ∀ L : Finset (AffineSubspace F (Fin 2 → F)),
      L.card = A.card ^ 2 →
      (∀ l ∈ L, A.card ≤ (P.filter (fun p => p ∈ l)).card) →
      A.card ^ 3 ≤ auditIncidences P L := by
    intro L hLcard hpoints
    have hsum : auditIncidences P L =
        ∑ l ∈ L, (P.filter (fun p => p ∈ l)).card := by
      unfold auditIncidences
      rw [Finset.card_filter,
        show (∑ i ∈ P.product L, if i.1 ∈ i.2 then (1 : ℕ) else 0) =
          ∑ l ∈ L, ∑ p ∈ P, if p ∈ l then (1 : ℕ) else 0 from
          Finset.sum_product_right P L (fun i => if i.1 ∈ i.2 then (1 : ℕ) else 0)]
      apply Finset.sum_congr rfl
      intro l _
      rw [Finset.card_filter]
    rw [hsum]
    calc A.card ^ 3 = ∑ _l ∈ L, A.card := by
            rw [Finset.sum_const, nsmul_eq_mul, hLcard]
            simp only [Nat.cast_id, pow_three, pow_two]
            ring
      _ ≤ ∑ l ∈ L, (P.filter (fun p => p ∈ l)).card :=
          Finset.sum_le_sum hpoints
  by_cases h0A : (0 : F) ∈ A
  · set S' : Finset F := A.erase 0 with hS'def
    have hS'sub : S' ⊆ S := by
      intro s hs
      rw [hS'def, Finset.mem_erase] at hs
      rw [hSdef]
      simp only [auditAdd]
      exact Finset.mem_image.mpr
        ⟨(s, 0), Finset.mem_product.mpr ⟨hs.2, h0A⟩, by simp⟩
    have hS'card : S'.card = A.card - 1 := by
      rw [hS'def, Finset.card_erase_of_mem h0A]
    set L0 : Finset (AffineSubspace F (Fin 2 → F)) :=
      ((A.erase 0).product A).image (fun p => lineGraph p.1 p.2) ∪
        {lineGraph (0 : F) (0 : F)} with hL0def
    set Lv : Finset (AffineSubspace F (Fin 2 → F)) :=
      S'.image lineVert with hLvdef
    set L : Finset (AffineSubspace F (Fin 2 → F)) := L0 ∪ Lv with hLdef
    have hAcard_pos : 0 < A.card := Finset.card_pos.mpr ⟨0, h0A⟩
    have hL0card : L0.card = (A.card - 1) * A.card + 1 := by
      rw [hL0def, Finset.card_union_of_disjoint]
      · rw [Finset.card_singleton, Finset.card_image_of_injOn]
        · rw [show ((A.erase 0).product A).card = (A.erase 0).card * A.card from
              Finset.card_product _ _, Finset.card_erase_of_mem h0A]
        · intro p hp q hq h
          obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
          have hp0 : p.1 ≠ 0 := (Finset.mem_erase.mp hp1).1
          obtain ⟨h1, h2⟩ := lineGraph_inj hp0 h
          exact Prod.ext h1 h2
      · rw [Finset.disjoint_singleton_right]
        intro hmem
        obtain ⟨p, hp, hpeq⟩ := Finset.mem_image.mp hmem
        obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
        have hp0 : p.1 ≠ 0 := (Finset.mem_erase.mp hp1).1
        have hpoint : (![p.2 + 1, p.1] : Fin 2 → F) ∈ lineGraph (0 : F) (0 : F) := by
          rw [← hpeq, mem_lineGraph]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
          ring
        rw [mem_lineGraph] at hpoint
        simp at hpoint
        exact hp0 hpoint
    have hLvcard : Lv.card = A.card - 1 := by
      rw [hLvdef, Finset.card_image_of_injOn, hS'card]
      intro a _ b _ h
      exact lineVert_inj h
    have hLcard : L.card = A.card ^ 2 := by
      rw [hLdef, Finset.card_union_of_disjoint, hL0card, hLvcard]
      · have h : (A.card - 1) * A.card + 1 + (A.card - 1) = A.card ^ 2 := by
          set n : ℕ := A.card - 1 with hndef
          have ha : A.card = n + 1 := by omega
          rw [ha]
          simp [pow_two]
          ring
        exact h
      · rw [Finset.disjoint_left]
        intro l hl0 hlv
        obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hlv
        rw [hL0def, Finset.mem_union] at hl0
        rcases hl0 with hl0 | hl0
        · obtain ⟨p, _, hpeq⟩ := Finset.mem_image.mp hl0
          exact lineVert_ne_lineGraph s p.1 p.2 hpeq.symm
        · rw [Finset.mem_singleton] at hl0
          exact lineVert_ne_lineGraph s 0 0 hl0
    refine ⟨P, L, ?_, hPcard, hLcard, ?_⟩
    · intro l hl
      rw [hLdef, Finset.mem_union] at hl
      rcases hl with hl | hl
      · rw [hL0def, Finset.mem_union] at hl
        rcases hl with hl | hl
        · obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hl
          exact lineGraph_direction_finrank p.1 p.2
        · rw [Finset.mem_singleton] at hl
          rw [hl]
          exact lineGraph_direction_finrank 0 0
      · obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hl
        exact lineVert_direction_finrank s
    · apply hincidences L hLcard
      intro l hl
      rw [hLdef, Finset.mem_union] at hl
      rcases hl with hl | hl
      · rw [hL0def, Finset.mem_union] at hl
        rcases hl with hl | hl
        · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hl
          obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
          exact hpoints_graph p.1 p.2 (Finset.mem_erase.mp hp1).2 hp2
        · rw [Finset.mem_singleton] at hl
          rw [hl]
          exact hpoints_zero h0A
      · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hl
        have hsS : s ∈ S := hS'sub hs
        by_cases hA1 : A.card = 1
        · have hS'empty : S' = ∅ := by
            apply Finset.card_eq_zero.mp
            rw [hS'card, hA1]
          rw [hS'empty] at hs
          simp at hs
        · have hex : ∃ c ∈ A, c ≠ 0 := by
            by_contra hcon
            push_neg at hcon
            have : A ⊆ {0} := by
              intro a ha
              rw [Finset.mem_singleton]
              exact hcon a ha
            have : A.card ≤ 1 := by
              calc A.card ≤ ({0} : Finset F).card := Finset.card_le_card this
                _ = 1 := Finset.card_singleton 0
            omega
          exact hpoints_vert s hsS hex
  · set L : Finset (AffineSubspace F (Fin 2 → F)) :=
      (A.product A).image (fun p => lineGraph p.1 p.2) with hLdef
    have hLcard : L.card = A.card ^ 2 := by
      rw [hLdef, Finset.card_image_of_injOn]
      · rw [show (A.product A).card = A.card * A.card from
            Finset.card_product _ _, pow_two]
      · intro p hp q hq h
        obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
        have hp0 : p.1 ≠ 0 := fun he => h0A (he ▸ hp1)
        obtain ⟨h1, h2⟩ := lineGraph_inj hp0 h
        exact Prod.ext h1 h2
    refine ⟨P, L, ?_, hPcard, hLcard, ?_⟩
    · intro l hl
      obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hl
      exact lineGraph_direction_finrank p.1 p.2
    · apply hincidences L hLcard
      intro l hl
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hl
      obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
      exact hpoints_graph p.1 p.2 hp1 hp2

end Sub.S9333
