import Mathlib
import Audit.A1768

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9444

open Audit.A1768 Finset

theorem auxParity {n : Nat} (x : Cube n) :
    cubeParity x = (cubeWeight x : ZMod 2) := by
  unfold cubeParity cubeWeight
  have hterm : ∀ i : Fin n, x i = if x i = 1 then (1 : ZMod 2) else 0 := by
    intro i
    by_cases h : x i = 1
    · simp [h]
    · have h0 : x i = 0 := by
        have hcases : ∀ b : ZMod 2, b = 0 ∨ b = 1 := by decide
        rcases hcases (x i) with h0 | h1
        · exact h0
        · exact absurd h1 h
      simp [h, h0]
  rw [Finset.sum_congr rfl (fun i _ => hterm i), ← Finset.sum_filter]
  simp

theorem auxNe {u v : ZMod 2} : u ≠ v ↔ u + v = 1 := by
  have hcases : ∀ a b : ZMod 2, a ≠ b ↔ a + b = 1 := by decide
  exact hcases u v

theorem auxKey {n : Nat} (f : Cube n → ZMod 2) (x m : Cube n) :
    (cubeDual f x ≠ cubeDual f (cubeShift x m)) ↔
      f x + f (cubeShift x m) + (cubeWeight m : ZMod 2) = 1 := by
  have hpar : cubeParity (cubeShift x m) = cubeParity x + cubeParity m := by
    unfold cubeParity cubeShift
    rw [← Finset.sum_add_distrib]
  unfold cubeDual
  rw [hpar, auxNe]
  simp only [auxParity]
  constructor
  · intro h
    have hcc : ∀ a : ZMod 2, a + a = 0 := by decide
    linear_combination h - hcc ((cubeWeight x : ZMod 2))
  · intro h
    have hcc : ∀ a : ZMod 2, a + a = 0 := by decide
    linear_combination h + hcc ((cubeWeight x : ZMod 2))

theorem auxSensitive {n k : Nat} (f : Cube n → ZMod 2) (x : Cube n) :
    sensitivePoint f k x ↔ dualSensitivePoint (cubeDual f) k x := by
  constructor
  · intro h m hm1 hmk
    have hsum : f x + f (cubeShift x m) = 1 := auxNe.mp (h m hm1 hmk)
    rw [auxKey]
    constructor
    · intro hd
      rw [hsum] at hd
      have hcases : ∀ b : ZMod 2, b = 0 ∨ b = 1 := by decide
      rcases hcases (cubeWeight m : ZMod 2) with h0 | h1
      · exact h0
      · rw [h1] at hd
        exact absurd hd (by decide)
    · intro hq
      rw [hsum, hq, add_zero]
  · intro h m hm1 hmk
    have hd := h m hm1 hmk
    rw [auxKey] at hd
    rw [auxNe]
    have hcases : ∀ b : ZMod 2, b = 0 ∨ b = 1 := by decide
    rcases hcases (cubeWeight m : ZMod 2) with h0 | h1
    · have h1' : f x + f (cubeShift x m) + (cubeWeight m : ZMod 2) = 1 :=
        hd.mpr h0
      rw [h0, add_zero] at h1'
      exact h1'
    · have hne : ¬ f x + f (cubeShift x m) + (cubeWeight m : ZMod 2) = 1 := by
        intro he
        have h0 : (cubeWeight m : ZMod 2) = 0 := hd.mp he
        rw [h1] at h0
        exact one_ne_zero h0
      rw [h1] at hne
      have hcases2 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
      rcases hcases2 (f x + f (cubeShift x m)) with h0 | h1'
      · rw [h0] at hne
        exact absurd (by decide : (0 : ZMod 2) + 1 = 1) hne
      · exact h1'

theorem auxWeightFlip {n : Nat} (a : Cube n) :
    cubeWeight (fun i => a i + 1) = n - cubeWeight a := by
  unfold cubeWeight
  have hset : Finset.univ.filter (fun i => a i + 1 = 1) =
      Finset.univ \ Finset.univ.filter (fun i => a i = 1) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff]
    have hcases : ∀ b : ZMod 2, b = 0 ∨ b = 1 := by decide
    rcases hcases (a i) with h0 | h1
    · simp [h0]
    · simp [h1]
  rw [hset, Finset.card_sdiff_of_subset (Finset.filter_subset _ _), Finset.card_univ]
  simp

theorem auxWalshDual {n : Nat} (f : Cube n → ZMod 2) (a : Cube n) :
    cubeWalsh (cubeDual f) a = cubeWalsh f (fun i => a i + 1) := by
  unfold cubeWalsh cubeDual cubeParity
  apply Finset.sum_congr rfl
  intro x _
  congr 1
  have hsum : (∑ i, x i) + ∑ i, a i * x i = ∑ i, (a i + 1) * x i := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  linear_combination hsum

theorem prove_claim_2 : claim_2 := by
  intro n k p f hsens hwalsh
  constructor
  · obtain ⟨x, hx⟩ := hsens
    exact ⟨x, (auxSensitive f x).mp hx⟩
  · intro a ha
    rw [auxWalshDual]
    apply hwalsh
    rw [auxWeightFlip]
    have hle : cubeWeight a ≤ n := by
      unfold cubeWeight
      calc (Finset.univ.filter (fun i => a i = 1)).card
          ≤ Finset.univ.card := Finset.card_le_card (Finset.filter_subset _ _)
        _ = n := by simp
    omega

end Sub.S9444
