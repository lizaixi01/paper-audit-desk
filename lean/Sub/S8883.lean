import Audit.A5435
import Mathlib.Data.Set.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Finset.Prod

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8883

open Audit.A5435 Finset

theorem solution : Audit.A5435.claim_4 := by
  classical
  constructor
  · intro P
    let t := (P ×ˢ P) ×ˢ P
    let f : (ℂ × ℂ) × ℂ → (ℂ × ℂ) × (ℂ × ℂ) :=
      fun u => (u.1, u.2, (u.2 - u.1.1) + u.1.2)
    unfold transQuadCount
    apply le_trans (b := (t.image f).card)
    · apply card_le_card
      rintro ⟨⟨x,y⟩,z,w⟩ h
      obtain ⟨h₁,h₂⟩ := mem_filter.mp h
      have ht := mem_product.mp (mem_filter.mp h₁).1
      refine mem_image.mpr ⟨((x,y),z),mem_product.mpr ⟨ht.1,(mem_product.mp ht.2).1⟩,?_⟩
      change z - x = w - y at h₂
      change ((x,y),z,z - x + y) = ((x,y),z,w)
      rw [h₂,sub_add_cancel]
    · refine card_image_le.trans ?_
      simp only [t, card_product, pow_succ, pow_zero, one_mul, le_refl]
  · refine ⟨1,one_pos,?_⟩
    intro P k hk hkp
    let W := fun b : ℂ => P.filter (fun y => y + b ∈ P)
    let D := (P ×ˢ P).image (fun u => u.2 - u.1)
    let B := D.filter (fun b => k ≤ (W b).card)
    have sub : GkTransSet P k ⊆ (B : Set ℂ) := by
      intro b hb
      change k ≤ (W b).card at hb
      obtain ⟨y,hy⟩ := card_pos.mp (lt_of_lt_of_le (by omega : 0 < k) hb)
      obtain ⟨hp,hq⟩ := mem_filter.mp hy
      exact mem_filter.mpr ⟨mem_image.mpr ⟨(y,y+b),mem_product.mpr ⟨hp,hq⟩,add_sub_cancel_left y b⟩,hb⟩
    let f : (Σ _ : ℂ, ℂ) → ℂ × ℂ := fun u => (u.2,u.2 + u.1)
    have inj : Function.Injective f := by
      rintro ⟨a,x⟩ ⟨b,y⟩ he
      change (x,x+a) = (y,y+b) at he
      have hxy := (Prod.mk.inj he).1
      subst y
      have hab := add_left_cancel (Prod.mk.inj he).2
      subst b
      rfl
    have cnt : (GkTransSet P k).ncard * k ≤ P.card * P.card := by
      calc
        _ ≤ B.card * k := Nat.mul_le_mul_right _ ((Set.ncard_le_ncard sub).trans_eq (Set.ncard_coe_finset B))
        _ = ∑ _b ∈ B, k := by simp
        _ ≤ ∑ b ∈ B, (W b).card := sum_le_sum (fun b hb => (mem_filter.mp hb).2)
        _ = (B.sigma W).card := (card_sigma B W).symm
        _ = ((B.sigma W).image f).card := (card_image_of_injective _ inj).symm
        _ ≤ (P ×ˢ P).card := by
          apply card_le_card
          intro u hu
          obtain ⟨v,hv,rfl⟩ := mem_image.mp hu
          exact mem_product.mpr (mem_filter.mp (mem_sigma.mp hv).2)
        _ = _ := card_product _ _
    have bound : (GkTransSet P k).ncard * k ^ 2 ≤ P.card ^ 3 := by
      rw [pow_succ, pow_one, ← mul_assoc, pow_succ, pow_two]
      exact Nat.mul_le_mul cnt hkp
    have hk' : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    rw [one_mul, le_div_iff₀ (pow_pos hk' 2)]
    exact_mod_cast bound

end Sub.S8883
