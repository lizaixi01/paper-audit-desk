import Mathlib
import Audit.A3307
import Audit.A3307s74

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3307s74

open Filter
open Audit.A3307 Audit.A3307s74

theorem solution : Audit.A3307.claim_74 ↔ Audit.A3307s74.claim_1 := by
  classical
  have inj : Function.Injective (fun a : ℕ+ => a.val) := by
    intro a b h
    exact Subtype.ext h
  have same : ∀ a : ℕ+, a ∈ leth ↔ a.val ∈ leathSet := by
    intro a
    constructor
    · rintro ⟨k, hk⟩
      exact ⟨k.val, k.pos, hk⟩
    · rintro ⟨k, hk, ha⟩
      exact ⟨⟨k, hk⟩, ha⟩
  have segmem : ∀ (n : ℕ) (x : ℕ+), x ∈ seg n ↔ x.val ≤ n := by
    intro n x
    simp only [seg, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact hi
    · intro hx
      have hp := x.pos
      refine ⟨x.val - 1, by omega, inj ?_⟩
      change x.val - 1 + 1 = x.val
      omega
  let ratio := fun n : ℕ => ((leathSet ∩ Set.Icc 1 n).ncard : ℝ) / (n : ℝ)
  have hr : ∀ n : ℕ, proportion leth (seg n) = ratio n := by
    intro n
    let F := (seg n).filter (· ∈ leth)
    have he : (fun x : ℕ+ => x.val) '' (F : Set ℕ+) = leathSet ∩ Set.Icc 1 n := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        obtain ⟨hs, hl⟩ := Finset.mem_filter.mp (show y ∈ F from hy)
        exact ⟨(same y).mp hl, y.pos, (segmem n y).mp hs⟩
      · rintro ⟨hx, hlo, hhi⟩
        let y : ℕ+ := ⟨x,hlo⟩
        exact ⟨y, Finset.mem_filter.mpr ⟨(segmem n y).mpr hhi, (same y).mpr hx⟩, rfl⟩
    have hc : (leathSet ∩ Set.Icc 1 n).ncard = F.card := by
      rw [← he, Set.ncard_image_of_injective _ inj, Set.ncard_coe_finset]
    have hs : (seg n).card = n := by
      have hp : Function.Injective plu := by
        intro i j h
        exact Nat.succ.inj (congrArg (fun a : ℕ+ => a.val) h)
      rw [seg, Finset.card_image_of_injective _ hp, Finset.card_range]
    change (F.card : ℝ) / ((seg n).card : ℝ) = _
    unfold ratio
    rw [hc,hs]
  have density : 0 < upper std leth ↔ posUpperDensity leathSet := by
    unfold upper upperD std
    simp only [hr]
    change (0 : ℝ) < limsup (ratio ∘ fun i : ℕ => i + 1) atTop ↔ 0 < limsup ratio atTop
    rw [limsup_comp, map_add_atTop_eq_nat]
  constructor
  · rintro ⟨hd, hn⟩
    have hp := density.mp hd
    have fail : ∀ t : ℕ, ∀ B : Set ℕ, B.Infinite →
        ∃ b ∈ B, ∃ c ∈ B, t + b + c ∉ leathSet := by
      intro t B hB
      by_contra! h
      -- Discard 0 and 1, shift each remaining summand down by one,
      -- and increase the translation by two. All three numbers are positive.
      let C : Set ℕ+ := {a | a.val + 1 ∈ B}
      have hC : C.Infinite := by
        intro hfin
        apply hB
        apply ((hfin.image (fun a : ℕ+ => a.val + 1)).union (Set.finite_Iic 1)).subset
        intro n hn'
        by_cases e : n ≤ 1
        · exact Or.inr e
        let a : ℕ+ := ⟨n-1,by omega⟩
        have ha : a.val + 1 = n := by change n-1+1 = n; omega
        exact Or.inl ⟨a, show a.val + 1 ∈ B by rwa [ha], ha⟩
      apply hn
      refine ⟨⟨t+2,by omega⟩, C, hC, ?_⟩
      intro b hb c hc
      apply (same _).mpr
      change b.val + c.val + (t+2) ∈ leathSet
      rw [show b.val + c.val + (t+2) = t + (b.val+1) + (c.val+1) by omega]
      exact h _ hb _ hc
    refine ⟨?_, hp, fail⟩
    intro h
    obtain ⟨t, B, hB, hmem⟩ := h leathSet hp
    obtain ⟨b,hb,c,hc,hbc⟩ := fail t B hB
    exact hbc (hmem b hb c hc)
  · rintro ⟨_,hp,fail⟩
    refine ⟨density.mpr hp, ?_⟩
    rintro ⟨t, B, hB, hmem⟩
    obtain ⟨_,⟨b,hb,rfl⟩,_,⟨c,hc,rfl⟩,hbc⟩ :=
      fail t.val ((fun x : ℕ+ => x.val) '' B) (hB.image inj.injOn)
    apply hbc
    rw [show t.val + b.val + c.val = b.val + c.val + t.val by omega]
    exact (same _).mp (hmem b hb c hc)

end Sub.S3307s74
