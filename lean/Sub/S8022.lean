import Mathlib
import Audit.A4765
import Audit.A4765s24

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8022

open Audit.A4765

theorem order_bridge (x y : D3) :
    (x ≤ y) ↔ Audit.A4765s24.below x.id y.id := by
  have h : ∀ i j : Fin 10,
      heThree.le i j ↔ Audit.A4765s24.below i j := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      norm_num [heThree, Nat.testBit, Audit.A4765s24.below, Audit.A4765s24.level]
  exact h x.id y.id

theorem table_bridge (x y : D3) :
    (table9 x y).id = Audit.A4765s24.tableNine x.id y.id := rfl

theorem sup_bridge (S : Set D3) :
    Audit.A4765s24.leastUpper (Dot.id '' S) (sSup S).id := by
  constructor
  · rintro _ ⟨s, hs, rfl⟩
    exact (order_bridge _ _).mp (le_sSup hs)
  · intro v hv
    exact (order_bridge _ (⟨v⟩ : D3)).mp
      (sSup_le fun s hs => (order_bridge _ (⟨v⟩ : D3)).mpr (hv s.id ⟨s, hs, rfl⟩))

theorem lub_unique (S : Set (Fin 10)) (u v : Fin 10)
    (hu : Audit.A4765s24.leastUpper S u)
    (hv : Audit.A4765s24.leastUpper S v) : u = v := by
  have h : (⟨u⟩ : D3) = ⟨v⟩ :=
    le_antisymm ((order_bridge _ _).mpr (hu.2 v hv.1))
      ((order_bridge _ _).mpr (hv.2 u hu.1))
  exact congrArg Dot.id h

theorem image_bridge (x : D3) (S : Set D3) :
    Dot.id '' (table9 x '' S) =
      Audit.A4765s24.tableNine x.id '' (Dot.id '' S) := by
  ext z
  simp only [Set.mem_image]
  constructor
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨y.id, ⟨y, hy, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨table9 x y, ⟨y, hy, rfl⟩, rfl⟩

theorem continuity_bridge :
    leftC table9 ↔
      ∀ x S u, S.Nonempty → Audit.A4765s24.leastUpper S u →
        Audit.A4765s24.leastUpper
          (Audit.A4765s24.tableNine x '' S) (Audit.A4765s24.tableNine x u) := by
  constructor
  · intro h x S u hn hu
    let V : Set D3 := Dot.id ⁻¹' S
    have im : Dot.id '' V = S := by
      ext z
      constructor
      · rintro ⟨v,hv,rfl⟩
        exact hv
      · intro hz
        exact ⟨⟨z⟩,hz,rfl⟩
    have vn : V.Nonempty := by
      obtain ⟨s,hs⟩ := hn
      exact ⟨⟨s⟩,hs⟩
    have su : (sSup V).id = u := lub_unique S _ _ (im ▸ sup_bridge V) hu
    have hs := sup_bridge (table9 (⟨x⟩ : D3) '' V)
    rw [← h _ V vn, image_bridge, im] at hs
    simpa only [table_bridge, su] using hs
  · intro h x S hn
    have hl := h x.id (Dot.id '' S) (sSup S).id (hn.image _) (sup_bridge S)
    have hr := sup_bridge (table9 x '' S)
    rw [image_bridge] at hr
    apply dot_inj
    exact lub_unique _ _ _ hl hr

theorem solution : Audit.A4765.claim_24 ↔ Audit.A4765s24.claim_1 := by
  change (tnorm table9 ∧ leftC table9) ↔ _
  rw [continuity_bridge]
  constructor
  · rintro ⟨h, hc⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, hc⟩
    · intro x y
      exact congrArg Dot.id (h.2.2.1 ⟨x⟩ ⟨y⟩)
    · intro x y z
      exact congrArg Dot.id (h.2.2.2 ⟨x⟩ ⟨y⟩ ⟨z⟩)
    · intro x
      exact ⟨congrArg Dot.id ((h.2.2.1 _ _).trans (h.1 ⟨x⟩)),
        congrArg Dot.id (h.1 ⟨x⟩)⟩
    · intro x y z hxy
      have hle := h.2.1 (⟨z⟩ : D3) ((order_bridge _ _).mpr hxy)
      rw [h.2.2.1 ⟨z⟩ ⟨x⟩, h.2.2.1 ⟨z⟩ ⟨y⟩] at hle
      exact (order_bridge _ _).mp hle
    · intro x y
      have hb := (toPseudo h).infBound (⟨x⟩ : D3) ⟨y⟩
      exact ⟨(order_bridge _ _).mp (hb.trans inf_le_left),
        (order_bridge _ _).mp (hb.trans inf_le_right)⟩
  · rintro ⟨hcom, hassoc, hid, hmono, _, hc⟩
    refine ⟨⟨?_, ?_, ?_, ?_⟩, hc⟩
    · intro x
      exact dot_inj (hid x.id).2
    · intro x y z hyz
      apply (order_bridge _ _).mpr
      change Audit.A4765s24.below
        (Audit.A4765s24.tableNine x.id y.id)
        (Audit.A4765s24.tableNine x.id z.id)
      rw [hcom x.id y.id, hcom x.id z.id]
      exact hmono y.id z.id x.id ((order_bridge _ _).mp hyz)
    · intro x y
      exact dot_inj (hcom x.id y.id)
    · intro x y z
      exact dot_inj (hassoc x.id y.id z.id)

end Sub.S8022
