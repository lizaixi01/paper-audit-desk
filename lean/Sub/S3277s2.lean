import Mathlib
import Audit.A3277
import Audit.A3277s2

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3277s2

theorem solution : Audit.A3277.claim_2 ↔ Audit.A3277s2.claim_1 := by
  constructor
  · intro h2
    intro Z _ _ N hN A B C hAcard hBcard hCcard G hGsub hC a0 b0 bp0 a1 b1 bp1 a2 b2 bp2 a3 b3 bp3 h0 h1 h2v h3 hf1 hf2 hf3
    simp only [Audit.A3277s2.f_1, Prod.mk.injEq] at hf1
    simp only [Audit.A3277s2.f_2, Prod.mk.injEq] at hf2
    refine ⟨hf1.1, hf1.2, hf2.1, ?_⟩
    rw [← hf2.1, ← hf2.2]
    by_cases hb : b1 = bp1
    · exact hb
    · have hsubB : ({b1, bp1} : Finset Z) ⊆ B := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact h1.2.1
        · exact h1.2.2.1
      have hcard2 : ({b1, bp1} : Finset Z).card = 2 := Finset.card_pair hb
      have h2le : 2 ≤ N := by
        have hle := Finset.card_le_card hsubB
        rw [hcard2] at hle
        exact le_trans hle hBcard
      have hsubG : ({(a1, b1), (a1, bp1)} : Finset (Z × Z)) ⊆ Finset.product {a1} {b1, bp1} := by
        intro p hp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl <;> simp
      have hpairne : (a1, b1) ≠ (a1, bp1) := by
        intro h
        apply hb
        exact congrArg Prod.snd h
      have hcardG : ({(a1, b1), (a1, bp1)} : Finset (Z × Z)).card = 2 := Finset.card_pair hpairne
      have hinj : Set.InjOn (fun ab : Z × Z => ab.1 - ab.2) (({(a1, b1), (a1, bp1)} : Finset (Z × Z)) : Set (Z × Z)) := by
        intro p hp q hq hd
        simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hp hq
        rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
        · rfl
        · have hd1 : a1 - b1 = a1 - bp1 := hd
          have e : b1 = bp1 := by
            calc b1 = a1 - (a1 - b1) := by abel
              _ = a1 - (a1 - bp1) := by rw [hd1]
              _ = bp1 := by abel
          rw [e]
        · have hd1 : a1 - bp1 = a1 - b1 := hd
          have e : b1 = bp1 := by
            calc b1 = a1 - (a1 - b1) := by abel
              _ = a1 - (a1 - bp1) := by rw [← hd1]
              _ = bp1 := by abel
          rw [e]
        · rfl
      have hproj : Audit.A3277.projectionHypotheses ({a1} : Finset Z) ({b1, bp1} : Finset Z) ({(a1, b1), (a1, bp1)} : Finset (Z × Z)) N := by
        refine ⟨hN, hsubG, ?_, ?_, ?_, hinj⟩
        · simp only [Finset.card_singleton]
          exact hN
        · rw [hcard2]
          exact h2le
        · have hle1 := Finset.card_image_le (s := ({(a1, b1), (a1, bp1)} : Finset (Z × Z))) (f := fun ab => ab.1 + ab.2)
          rw [hcardG] at hle1
          exact le_trans hle1 h2le
      have hpath : Audit.A3277.KatzTaoPath (⟨(a1, b1, bp1), by simp, by simp⟩ : Audit.A3277.ProjectionFork ({(a1, b1), (a1, bp1)} : Finset (Z × Z))) (⟨(a1, b1, bp1), by simp, by simp⟩ : Audit.A3277.ProjectionFork ({(a1, b1), (a1, bp1)} : Finset (Z × Z))) (⟨(a1, b1, bp1), by simp, by simp⟩ : Audit.A3277.ProjectionFork ({(a1, b1), (a1, bp1)} : Finset (Z × Z))) (⟨(a1, b1, bp1), by simp, by simp⟩ : Audit.A3277.ProjectionFork ({(a1, b1), (a1, bp1)} : Finset (Z × Z))) := ⟨rfl, rfl, rfl, rfl, rfl⟩
      obtain ⟨_, _, _, hlast⟩ := h2 Z {a1} {b1, bp1} {(a1, b1), (a1, bp1)} N hproj (⟨(a1, b1, bp1), by simp, by simp⟩ : Audit.A3277.ProjectionFork ({(a1, b1), (a1, bp1)} : Finset (Z × Z))) (⟨(a1, b1, bp1), by simp, by simp⟩ : Audit.A3277.ProjectionFork ({(a1, b1), (a1, bp1)} : Finset (Z × Z))) (⟨(a1, b1, bp1), by simp, by simp⟩ : Audit.A3277.ProjectionFork ({(a1, b1), (a1, bp1)} : Finset (Z × Z))) (⟨(a1, b1, bp1), by simp, by simp⟩ : Audit.A3277.ProjectionFork ({(a1, b1), (a1, bp1)} : Finset (Z × Z))) hpath
      exact hlast
  · intro h1
    intro Z _ _ A B G N hproj v0 v1 v2 v3 hpath
    obtain ⟨hN, hGsub, hAcard, hBcard, himgcard, -⟩ := hproj
    obtain ⟨hp1, hp2, hp2eq, hp4, hp5⟩ := hpath
    have hm0 := v0.property
    have hm1 := v1.property
    have hm2 := v2.property
    have hm3 := v3.property
    have ha0 : v0.val.1 ∈ A := (Finset.mem_product.mp (hGsub hm0.1)).1
    have hb0 : v0.val.2.1 ∈ B := (Finset.mem_product.mp (hGsub hm0.1)).2
    have hbp0 : v0.val.2.2 ∈ B := (Finset.mem_product.mp (hGsub hm0.2)).2
    have ha1 : v1.val.1 ∈ A := (Finset.mem_product.mp (hGsub hm1.1)).1
    have hb1 : v1.val.2.1 ∈ B := (Finset.mem_product.mp (hGsub hm1.1)).2
    have hbp1 : v1.val.2.2 ∈ B := (Finset.mem_product.mp (hGsub hm1.2)).2
    have ha2 : v2.val.1 ∈ A := (Finset.mem_product.mp (hGsub hm2.1)).1
    have hb2 : v2.val.2.1 ∈ B := (Finset.mem_product.mp (hGsub hm2.1)).2
    have hbp2 : v2.val.2.2 ∈ B := (Finset.mem_product.mp (hGsub hm2.2)).2
    have ha3 : v3.val.1 ∈ A := (Finset.mem_product.mp (hGsub hm3.1)).1
    have hb3 : v3.val.2.1 ∈ B := (Finset.mem_product.mp (hGsub hm3.1)).2
    have hbp3 : v3.val.2.2 ∈ B := (Finset.mem_product.mp (hGsub hm3.2)).2
    have hf1 : Audit.A3277s2.f_1 (v0.val.1, v0.val.2.1, v0.val.2.2) = Audit.A3277s2.f_1 (v1.val.1, v1.val.2.1, v1.val.2.2) := by
      simp only [Audit.A3277s2.f_1, Prod.mk.injEq]
      exact ⟨hp1, hp2⟩
    have hf2 : Audit.A3277s2.f_2 (v1.val.1, v1.val.2.1, v1.val.2.2) = Audit.A3277s2.f_2 (v2.val.1, v2.val.2.1, v2.val.2.2) := by
      simp only [Audit.A3277s2.f_2, Prod.mk.injEq]
      exact ⟨by rw [hp2eq], by rw [hp2eq]⟩
    have hf3 : Audit.A3277s2.f_3 (v2.val.1, v2.val.2.1, v2.val.2.2) = Audit.A3277s2.f_3 (v3.val.1, v3.val.2.1, v3.val.2.2) := by
      simp only [Audit.A3277s2.f_3, Prod.mk.injEq]
      exact ⟨hp4, hp5⟩
    exact h1 Z N hN A B (G.image fun p => p.1 + p.2) hAcard hBcard himgcard G hGsub rfl v0.val.1 v0.val.2.1 v0.val.2.2 v1.val.1 v1.val.2.1 v1.val.2.2 v2.val.1 v2.val.2.1 v2.val.2.2 v3.val.1 v3.val.2.1 v3.val.2.2 ⟨ha0, hb0, hbp0, hm0.1, hm0.2⟩ ⟨ha1, hb1, hbp1, hm1.1, hm1.2⟩ ⟨ha2, hb2, hbp2, hm2.1, hm2.2⟩ ⟨ha3, hb3, hbp3, hm3.1, hm3.2⟩ hf1 hf2 hf3

end Sub.S3277s2
