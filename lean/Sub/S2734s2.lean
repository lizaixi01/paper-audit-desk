import Mathlib
import Audit.A2734
import Audit.A2734s2

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2734s2

theorem solution : Audit.A2734.claim_2 ↔ Audit.A2734s2.claim_1 := by
  constructor
  · intro h2 Z _ A B G _ a0 a1 a2 a3 b0 b1 b2 b3 bp0 bp1 bp2 bp3
      _ _ _ _ _ _ _ _ _ _ _ _
      _ _ _ _ _ _ _ _
      h01 h01b h12b h23b
    have ha0b0 : a0 + b0 = a1 + b1 := congrArg Prod.fst h01
    have ha0bp0 : a0 + bp0 = a1 + bp1 := congrArg Prod.snd h01
    have hb01 : b0 = b1 := congrArg Prod.fst h01b
    have hbp01 : bp0 = bp1 := congrArg Prod.snd h01b
    have hb12 : b1 = b2 := congrArg Prod.fst h12b
    have hbp12 : bp1 = bp2 := congrArg Prod.snd h12b
    have ha2b2 : a2 + b2 = a3 + b3 := congrArg Prod.fst h23b
    classical
    let a0' : Z × ℤ := (a0, 0)
    let a2' : Z × ℤ := (a2, 10)
    let a3' : Z × ℤ := (a3, 20)
    let b0' : Z × ℤ := (b0, 0)
    let b3' : Z × ℤ := (b3, -10)
    let bp0' : Z × ℤ := (bp0, 0)
    let A' : Finset (Z × ℤ) := {a0', a2', a3'}
    let B' : Finset (Z × ℤ) := {b0', bp0', b3'}
    let G' : Finset ((Z × ℤ) × (Z × ℤ)) :=
      {(a0', b0'), (a0', bp0'), (a2', b0'), (a2', bp0'), (a3', b3'), (a3', bp0')}
    have hsub' : G' ⊆ A'.product B' := by
      intro p hp
      dsimp only [G'] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact Finset.mem_product.mpr ⟨by simp [A'], by simp [B']⟩
    have hA' : A'.card ≤ 6 := by
      dsimp only [A']
      have h1 := Finset.card_insert_le a0' {a2', a3'}
      have h2' := Finset.card_insert_le a2' {a3'}
      have h3 := Finset.card_singleton a3'
      omega
    have hB' : B'.card ≤ 6 := by
      dsimp only [B']
      have h1 := Finset.card_insert_le b0' {bp0', b3'}
      have h2' := Finset.card_insert_le bp0' {b3'}
      have h3 := Finset.card_singleton b3'
      omega
    have hG' : G'.card ≤ 6 := by
      dsimp only [G']
      have h1 := Finset.card_insert_le (a0', b0')
        {(a0', bp0'), (a2', b0'), (a2', bp0'), (a3', b3'), (a3', bp0')}
      have h2' := Finset.card_insert_le (a0', bp0')
        {(a2', b0'), (a2', bp0'), (a3', b3'), (a3', bp0')}
      have h3 := Finset.card_insert_le (a2', b0')
        {(a2', bp0'), (a3', b3'), (a3', bp0')}
      have h4 := Finset.card_insert_le (a2', bp0') {(a3', b3'), (a3', bp0')}
      have h5 := Finset.card_insert_le (a3', b3') {(a3', bp0')}
      have h6 := Finset.card_singleton (a3', bp0')
      omega
    have hImg' : (G'.image fun ab => ab.1 + ab.2).card ≤ 6 :=
      Finset.card_image_le.trans hG'
    have hinj' : Set.InjOn (fun ab : (Z × ℤ) × (Z × ℤ) => ab.1 - ab.2)
        (G' : Set ((Z × ℤ) × (Z × ℤ))) := by
      have hsub : ∀ {u v w : Z}, u - v = u - w → v = w := by
        intro u v w huvw
        calc
          v = u - (u - v) := by abel
          _ = u - (u - w) := by rw [huvw]
          _ = w := by abel
      intro x hx y hy heq
      rw [Finset.mem_coe] at hx hy
      dsimp only [G'] at hx hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
      have hfst : x.1.1 - x.2.1 = y.1.1 - y.2.1 := by
        simpa using congrArg Prod.fst heq
      have hsnd : x.1.2 - x.2.2 = y.1.2 - y.2.2 := by
        simpa using congrArg Prod.snd heq
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;>
        rcases hy with rfl | rfl | rfl | rfl | rfl | rfl <;>
        dsimp only [a0', a2', a3', b0', b3', bp0'] at hfst hsnd
      all_goals first
        | rfl
        | omega
        | (have hb := hsub hfst; simp only [b0', bp0', hb])
    have hproj : Audit.A2734.projectionHypotheses A' B' G' 6 :=
      ⟨by decide, hsub', hA', hB', hImg', hinj'⟩
    let v0' : Audit.A2734.ProjectionFork G' := ⟨(a0', b0', bp0'), by simp [G']⟩
    let v1' : Audit.A2734.ProjectionFork G' := ⟨(a0', b0', bp0'), by simp [G']⟩
    let v2' : Audit.A2734.ProjectionFork G' := ⟨(a2', b0', bp0'), by simp [G']⟩
    let v3' : Audit.A2734.ProjectionFork G' := ⟨(a3', b3', bp0'), by simp [G']⟩
    have hpath : Audit.A2734.KatzTaoPath v0' v1' v2' v3' := by
      refine ⟨rfl, rfl, rfl, ?_, rfl⟩
      refine Prod.ext ?_ ?_
      · simpa [v2', v3', a2', a3', b0', b3', hb01, hb12] using ha2b2
      · simp [v2', v3', a2', a3', b0', b3']
        try omega
    have hres := h2 (Z × ℤ) A' B' G' 6 hproj v0' v1' v2' v3' hpath
    have hb0bp0 : b0 = bp0 := congrArg Prod.fst hres.2.2.2
    have hb2bp2 : b2 = bp2 := by
      rw [← hb12, ← hb01, hb0bp0, hbp01, hbp12]
    exact ⟨ha0b0, ha0bp0, hb12, hb2bp2⟩
  · intro h1 Z _ _ A B G N hproj v0 v1 v2 v3 hpath
    have hG : ∀ p ∈ G, p.1 ∈ A ∧ p.2 ∈ B := fun p hp =>
      Finset.mem_product.mp (hproj.2.1 hp)
    rcases hpath with ⟨h01, h01', h12, h23, h23'⟩
    have hres := h1 Z A B G hG
      v1.val.1 v1.val.1 v2.val.1 v3.val.1
      v1.val.2.1 v1.val.2.1 v2.val.2.1 v3.val.2.1
      v1.val.2.2 v1.val.2.2 v2.val.2.2 v3.val.2.2
      (hG _ v1.property.1).1 (hG _ v1.property.1).1 (hG _ v2.property.1).1 (hG _ v3.property.1).1
      (hG _ v1.property.1).2 (hG _ v1.property.1).2 (hG _ v2.property.1).2 (hG _ v3.property.1).2
      (hG _ v1.property.2).2 (hG _ v1.property.2).2 (hG _ v2.property.2).2 (hG _ v3.property.2).2
      v1.property.1 v1.property.2
      v1.property.1 v1.property.2
      v2.property.1 v2.property.2
      v3.property.1 v3.property.2
      rfl rfl h12 (Prod.ext h23 h23')
    exact ⟨h01, h01', congrArg Prod.fst h12, hres.2.2.2⟩

end Sub.S2734s2
