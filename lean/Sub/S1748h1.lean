import Mathlib
import Audit.A1748

set_option autoImplicit false

namespace Sub.S1748h1

theorem solution : ¬ Audit.A1748.claim_1 := by
  intro h
  obtain ⟨scale, hscale, threshold, hclaim⟩ := h
  obtain ⟨N, hN⟩ := exists_nat_gt (max (threshold : ℝ) (max 3 scale⁻¹))
  have ht_le : (threshold : ℝ) ≤ max (threshold : ℝ) (max 3 scale⁻¹) := le_max_left _ _
  have h3_le : (3 : ℝ) ≤ max (threshold : ℝ) (max 3 scale⁻¹) :=
    le_trans (le_max_left _ _) (le_max_right _ _)
  have hinv_le : scale⁻¹ ≤ max (threshold : ℝ) (max 3 scale⁻¹) :=
    le_trans (le_max_right _ _) (le_max_right _ _)
  have hNthresh : (threshold : ℝ) < (N : ℝ) := lt_of_le_of_lt ht_le hN
  have hN3r : (3 : ℝ) < (N : ℝ) := lt_of_le_of_lt h3_le hN
  have hNinv : scale⁻¹ < (N : ℝ) := lt_of_le_of_lt hinv_le hN
  have hN3 : 3 < N := by exact_mod_cast hN3r
  have hthreshN : threshold < N := by exact_mod_cast hNthresh
  obtain ⟨p, hpN, hpPrime⟩ := Nat.exists_infinite_primes N
  have hpgt2 : 2 < p := by omega
  have hthreshp : threshold ≤ p := by omega
  haveI : NeZero p := ⟨hpPrime.pos.ne'⟩
  have hcard_univ : (Finset.univ : Finset (ZMod p)).card = p := by
    rw [Finset.card_univ, ZMod.card]
  have hsum_eq : Audit.A1748.sumImage ({0} : Finset (ZMod p)) ({0} : Finset (ZMod p)) = {0} := by
    apply Finset.Subset.antisymm
    · intro x hx
      simp only [Audit.A1748.sumImage, Finset.mem_image, Finset.mem_product, Finset.mem_singleton] at hx
      obtain ⟨⟨a, b⟩, ⟨rfl, rfl⟩, hxb⟩ := hx
      simp only [Finset.mem_singleton]
      simpa using hxb.symm
    · intro x hx
      simp only [Finset.mem_singleton] at hx
      subst hx
      simp only [Audit.A1748.sumImage, Finset.mem_image, Finset.mem_product, Finset.mem_singleton]
      exact ⟨(0, 0), by simp, by simp⟩
  have hprod_eq : Audit.A1748.productImage ({0} : Finset (ZMod p)) Finset.univ = {0} := by
    apply Finset.Subset.antisymm
    · intro x hx
      simp only [Audit.A1748.productImage, Finset.mem_image, Finset.mem_product, Finset.mem_singleton] at hx
      obtain ⟨⟨a, c⟩, ⟨rfl, -⟩, hxc⟩ := hx
      simp only [Finset.mem_singleton]
      simpa using hxc.symm
    · intro x hx
      simp only [Finset.mem_singleton] at hx
      subst hx
      simp only [Audit.A1748.productImage, Finset.mem_image, Finset.mem_product, Finset.mem_singleton]
      exact ⟨(0, 0), by simp, by simp⟩
  have hsum_card : (Audit.A1748.sumImage ({0} : Finset (ZMod p)) ({0} : Finset (ZMod p))).card = 1 := by
    rw [hsum_eq, Finset.card_singleton]
  have hprod_card : (Audit.A1748.productImage ({0} : Finset (ZMod p)) Finset.univ).card = 1 := by
    rw [hprod_eq, Finset.card_singleton]
  have hle1 : ({0} : Finset (ZMod p)).card ≤ ({0} : Finset (ZMod p)).card := le_refl _
  have hle2 : ({0} : Finset (ZMod p)).card ≤ (Finset.univ : Finset (ZMod p)).card := by
    rw [Finset.card_singleton, hcard_univ]
    omega
  have hle3 : ({0} : Finset (ZMod p)).card ^ 2 ≤ p := by
    have h1p : 1 ≤ p := by omega
    rw [Finset.card_singleton]
    simpa using h1p
  have hspec := hclaim p hpPrime hpgt2 hthreshp ({0} : Finset (ZMod p)) ({0} : Finset (ZMod p)) Finset.univ hle1 hle2 hle3
  rw [Finset.card_singleton, hcard_univ, hsum_card, hprod_card] at hspec
  simp only [Nat.cast_one, one_pow, mul_one, one_mul] at hspec
  have hscaleN : (1 : ℝ) < scale * (N : ℝ) := by
    have hh := mul_lt_mul_of_pos_left hNinv hscale
    rw [mul_inv_cancel₀ hscale.ne'] at hh
    exact hh
  have hpgeN : (N : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpN
  have hp1R : (1 : ℝ) ≤ (p : ℝ) := by
    have h1p : 1 ≤ p := by omega
    exact_mod_cast h1p
  have hNp2 : (N : ℝ) ≤ (p : ℝ) ^ 2 := by
    calc (N : ℝ) ≤ (p : ℝ) := hpgeN
      _ = (p : ℝ) * 1 := by ring
      _ ≤ (p : ℝ) * (p : ℝ) := mul_le_mul_of_nonneg_left hp1R (by positivity)
      _ = (p : ℝ) ^ 2 := by ring
  have hscale_le : scale * (N : ℝ) ≤ scale * (p : ℝ) ^ 2 :=
    mul_le_mul_of_nonneg_left hNp2 hscale.le
  linarith

end Sub.S1748h1
