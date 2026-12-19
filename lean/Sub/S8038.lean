import Audit.A7056

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8038

open Finset
open Audit.A7056 (signSum SSum sqWeights)

theorem sum_odd (f : ℕ → ℝ) (n : ℕ) (hf : ∀ i, f (2*i) = 0) :
    ∑ j ∈ Finset.range (2*n), f j = ∑ i ∈ Finset.range n, f (2*i+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [show 2*(n+1) = 2*n+1+1 by ring]
      rw [Finset.sum_range_succ, Finset.sum_range_succ, ih, hf n, add_zero]
      rw [Finset.sum_range_succ]

theorem signSum_odd_form (a : ℕ) (b : ℝ) (t : List (ℕ × ℝ)) (n : ℕ) :
    signSum ((a, b) :: t) (2*n)
      = ∑ i ∈ Finset.range n, 2 * b ^ (2*i+2) / ((2*i+2 : ℕ) : ℝ) ^ a * signSum t (2*i+2) := by
  have hfs : ∀ i : ℕ,
      ((b ^ (2*i+1) + (-b) ^ (2*i+1)) / ((2*i+1 : ℕ) : ℝ) ^ a * signSum t (2*i+1)) = 0 := by
    intro i
    have hodd : Odd (2*i+1) := ⟨i, by ring⟩
    rw [hodd.neg_pow, add_neg_cancel, zero_div, zero_mul]
  change (∑ j ∈ Finset.range (2*n), ((b ^ (j+1) + (-b) ^ (j+1)) / ((j+1 : ℕ) : ℝ) ^ a * signSum t (j+1))) = _
  rw [sum_odd _ n hfs]
  apply Finset.sum_congr rfl
  intro i hi
  rw [show 2*i+1+1 = 2*i+2 by ring]
  have heven : Even (2*i+2) := ⟨i+1, by ring⟩
  rw [heven.neg_pow]
  ring

theorem prove_claim_2 : Audit.A7056.claim_2 := by
  intro l
  induction l with
  | nil =>
      intro n hn h1 h2
      simp [signSum, SSum, sqWeights]
  | cons p t ih =>
      intro n hn h1 h2
      obtain ⟨a, b⟩ := p
      have h1t : ∀ q ∈ t, 1 ≤ q.1 := fun q hq => h1 q (List.mem_cons_of_mem (a, b) hq)
      have h2t : ∀ q ∈ t, 0 < q.2 := fun q hq => h2 q (List.mem_cons_of_mem (a, b) hq)
      have hfs : ∀ i : ℕ,
          ((b ^ (2*i+1) + (-b) ^ (2*i+1)) / ((2*i+1 : ℕ) : ℝ) ^ a * signSum t (2*i+1)) = 0 := by
        intro i
        have hodd : Odd (2*i+1) := ⟨i, by ring⟩
        rw [hodd.neg_pow, add_neg_cancel, zero_div, zero_mul]
      have hterm : ∀ i : ℕ,
          ((b ^ (2*i+2) + (-b) ^ (2*i+2)) / ((2*i+2 : ℕ) : ℝ) ^ a * signSum t (2*i+2))
            = 2 * ((2 : ℝ) ^ a)⁻¹ * ((b^2) ^ (i+1) / ((i+1 : ℕ) : ℝ) ^ a * signSum t (2*(i+1))) := by
        intro i
        have heven : Even (2*i+2) := ⟨i+1, by ring⟩
        have hb : b ^ (2*i+2) = (b^2) ^ (i+1) := by
          rw [show 2*i+2 = 2*(i+1) by ring, pow_mul]
        have hcast : ((2*i+2 : ℕ) : ℝ) = 2 * ((i+1 : ℕ) : ℝ) := by push_cast; ring
        have hsgn : signSum t (2*i+2) = signSum t (2*(i+1)) := by
          rw [show 2*(i+1) = 2*i+2 by ring]
        rw [heven.neg_pow, hb, hcast, mul_pow, hsgn]
        have h2a : ((2 : ℝ) ^ a) ≠ 0 := by positivity
        have hia : (((i+1 : ℕ) : ℝ) ^ a) ≠ 0 := by
          apply pow_ne_zero
          exact_mod_cast Nat.succ_ne_zero i
        have hmul : (2 : ℝ) ^ a * ((i+1 : ℕ) : ℝ) ^ a ≠ 0 := mul_ne_zero h2a hia
        field_simp
        ring
      have hCD : 2 * ((2 : ℝ) ^ a)⁻¹ * (2:ℝ) ^ ((t.length : ℤ) - ((t.map Prod.fst).sum : ℤ))
          = (2:ℝ) ^ ((((a, b) :: t).length : ℤ) - ((((a, b) :: t).map Prod.fst).sum : ℤ)) := by
        have hza : (2 : ℝ) * ((2 : ℝ) ^ a)⁻¹ = (2 : ℝ) ^ ((1 : ℤ) - (a : ℤ)) := by
          rw [show (1 : ℤ) - (a : ℤ) = 1 + -(a : ℤ) by ring]
          rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one, zpow_neg, zpow_natCast]
        rw [hza, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
        congr 1
        simp only [List.length_cons, List.map_cons, List.sum_cons]
        push_cast
        ring
      calc signSum ((a, b) :: t) (2*n)
          = ∑ j ∈ Finset.range (2*n), ((b ^ (j+1) + (-b) ^ (j+1)) / ((j+1 : ℕ) : ℝ) ^ a * signSum t (j+1)) := rfl
        _ = ∑ i ∈ Finset.range n, ((b ^ (2*i+1+1) + (-b) ^ (2*i+1+1)) / ((2*i+1+1 : ℕ) : ℝ) ^ a * signSum t (2*i+1+1)) := by
              rw [sum_odd _ n hfs]
        _ = ∑ i ∈ Finset.range n, (2 * ((2 : ℝ) ^ a)⁻¹ * ((b^2) ^ (i+1) / ((i+1 : ℕ) : ℝ) ^ a * signSum t (2*(i+1)))) := by
              apply Finset.sum_congr rfl
              intro i hi
              rw [show 2*i+1+1 = 2*i+2 by ring]
              exact hterm i
        _ = ∑ i ∈ Finset.range n, (2 * ((2 : ℝ) ^ a)⁻¹ * ((b^2) ^ (i+1) / ((i+1 : ℕ) : ℝ) ^ a * ((2:ℝ) ^ ((t.length : ℤ) - ((t.map Prod.fst).sum : ℤ)) * SSum (sqWeights t) (i+1)))) := by
              apply Finset.sum_congr rfl
              intro i hi
              rw [ih (i+1) (Nat.succ_le_succ (Nat.zero_le i)) h1t h2t]
        _ = (2 * ((2 : ℝ) ^ a)⁻¹ * (2:ℝ) ^ ((t.length : ℤ) - ((t.map Prod.fst).sum : ℤ))) * (∑ i ∈ Finset.range n, ((b^2) ^ (i+1) / ((i+1 : ℕ) : ℝ) ^ a * SSum (sqWeights t) (i+1))) := by
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro i hi
              ring
        _ = (2:ℝ) ^ ((((a, b) :: t).length : ℤ) - ((((a, b) :: t).map Prod.fst).sum : ℤ)) * SSum (sqWeights ((a, b) :: t)) n := by
              rw [hCD]
              rfl

end Sub.S8038
