import Mathlib
import Audit.A9075

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9455

open Audit.A9075

theorem prove_claim_2 : claim_2 := by
  intro c₀ hc₀
  refine ⟨2 / c₀, c₀ ^ 2 / 2, by positivity, by positivity, ?_⟩
  intro α β A B R X hB hX hCX hcX
  classical
  set r : β → ℝ := fun b => ((A.filter fun a => R a b).card : ℝ) with hr
  have hrel : (auditRelationCount A B R : ℝ) = ∑ b ∈ B, r b := by
    simp [auditRelationCount, r]
  have htri : (auditTripleCount A B R : ℝ) = ∑ b ∈ B, (r b ^ 2 - r b) := by
    simp only [auditTripleCount]
    rw [Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro b _
    have h := Finset.offDiag_card (A.filter fun a => R a b)
    rw [h]
    set n := (A.filter fun a => R a b).card with hn
    have hle : n ≤ n * n := Nat.le_mul_self n
    rw [Nat.cast_sub hle]
    push_cast
    simp [r, hn]
    ring
  set S : ℝ := ∑ b ∈ B, r b with hSdef
  set Q : ℝ := ∑ b ∈ B, r b ^ 2 with hQdef
  set N : ℝ := (B.card : ℝ) with hNdef
  have hN : 0 < N := by
    rw [hNdef]
    exact_mod_cast Finset.card_pos.mpr hB
  have hrnn : ∀ b ∈ B, 0 ≤ r b := fun b _ => by positivity
  have hSnn : 0 ≤ S := Finset.sum_nonneg hrnn
  have hcauchy : S ^ 2 ≤ N * Q := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq B (fun _ => (1 : ℝ)) r
    simpa [hSdef, hQdef, hNdef, Finset.sum_const, nsmul_eq_mul] using h
  have hS1 : c₀ * X ≤ S := by rw [← hrel]; exact hcX
  have hS2 : 2 * N ≤ S := by
    have h1 : (2 / c₀) * N ≤ X := hCX
    have h2 : 2 * N ≤ c₀ * X := by
      have h3 := mul_le_mul_of_nonneg_left h1 hc₀.le
      have h4 : c₀ * (2 / c₀ * N) = 2 * N := by field_simp
      rwa [h4] at h3
    linarith
  have htri2 : (auditTripleCount A B R : ℝ) = Q - S := by
    rw [htri, Finset.sum_sub_distrib]
  rw [htri2]
  rw [div_le_iff₀ hN]
  have key1 : (c₀ * X) ^ 2 ≤ S ^ 2 := by
    apply sq_le_sq' _ hS1
    have : 0 ≤ c₀ * X := mul_nonneg hc₀.le hX.le
    linarith
  have key2 : 0 ≤ S * (S - 2 * N) :=
    mul_nonneg hSnn (by linarith)
  nlinarith [hcauchy, key1, key2, hN]

end Sub.S9455
