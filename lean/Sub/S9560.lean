import Mathlib
import Audit.A8019

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9560

open Audit.A8019 Finset Filter
open scoped Topology

theorem auxCoeffDec (n : ℕ) :
    (number (decreasing 1) (n + 3) : ℤ) - 2 * (number (decreasing 1) (n + 2) : ℤ)
      + (number (decreasing 1) n : ℤ) = 0 := by
  have h8 := prove_claim_8 1 (by norm_num)
  have hc := congrArg (PowerSeries.coeff (n + 3)) h8
  norm_num at hc
  rw [show (1 - 2 * PowerSeries.X + PowerSeries.X ^ 3)
      * PowerSeries.mk (fun n => (number (decreasing 1) n : ℤ))
      = PowerSeries.mk (fun n => (number (decreasing 1) n : ℤ))
        - 2 * (PowerSeries.X * PowerSeries.mk (fun n => (number (decreasing 1) n : ℤ)))
        + PowerSeries.X ^ 3 * PowerSeries.mk (fun n => (number (decreasing 1) n : ℤ)) by ring] at hc
  simp [PowerSeries.coeff_X_pow_mul] at hc
  omega

theorem auxCoeffDecInit (k : ℕ) (hk : k ≤ 2) :
    (number (decreasing 1) k : ℤ) = k + 1 := by
  have h8 := prove_claim_8 1 (by norm_num)
  norm_num at h8
  rw [show (1 - 2 * PowerSeries.X + PowerSeries.X ^ 3)
      * PowerSeries.mk (fun n => (number (decreasing 1) n : ℤ))
      = PowerSeries.mk (fun n => (number (decreasing 1) n : ℤ))
        - 2 * (PowerSeries.X * PowerSeries.mk (fun n => (number (decreasing 1) n : ℤ)))
        + PowerSeries.X ^ 3 * PowerSeries.mk (fun n => (number (decreasing 1) n : ℤ)) by ring] at h8
  have hc0 := congrArg (PowerSeries.coeff 0) h8
  have hc1 := congrArg (PowerSeries.coeff 1) h8
  have hc2 := congrArg (PowerSeries.coeff 2) h8
  simp [PowerSeries.coeff_X_pow_mul'] at hc0 hc1 hc2
  interval_cases k <;> omega

theorem auxNumberDec (n : ℕ) : number (decreasing 1) n = Nat.fib (n + 2) := by
  have key : ∀ n : ℕ, number (decreasing 1) n = Nat.fib (n + 2)
      ∧ number (decreasing 1) (n + 1) = Nat.fib (n + 3)
      ∧ number (decreasing 1) (n + 2) = Nat.fib (n + 4) := by
    intro n
    induction n with
    | zero =>
      refine ⟨?_, ?_, ?_⟩
      · have h := auxCoeffDecInit 0 (by norm_num)
        norm_num at h ⊢
        omega
      · have h := auxCoeffDecInit 1 (by norm_num)
        norm_num at h ⊢
        omega
      · have h := auxCoeffDecInit 2 (by norm_num)
        norm_num at h ⊢
        omega
    | succ n ih =>
      refine ⟨ih.2.1, ih.2.2, ?_⟩
      have hrec := auxCoeffDec n
      rw [ih.1, ih.2.2] at hrec
      have hfib : (Nat.fib (n + 5) : ℤ) = 2 * Nat.fib (n + 4) - Nat.fib (n + 2) := by
        have e1 : Nat.fib (n + 5) = Nat.fib (n + 3) + Nat.fib (n + 4) := by
          rw [show n + 5 = (n + 3) + 2 by omega, Nat.fib_add_two]
        have e2 : Nat.fib (n + 4) = Nat.fib (n + 2) + Nat.fib (n + 3) := by
          rw [show n + 4 = (n + 2) + 2 by omega, Nat.fib_add_two]
        omega
      have hgoal : (number (decreasing 1) (n + 3) : ℤ) = Nat.fib (n + 5) := by
        omega
      have hcast : number (decreasing 1) (n + 3) = Nat.fib (n + 5) := by
        exact_mod_cast hgoal
      rw [show n + 1 + 2 = n + 3 by omega, show n + 1 + 4 = n + 5 by omega]
      exact hcast
  exact (key n).1

theorem auxNumberAvoid (n : ℕ) : number (avoid 1) n = Nat.fib (n + 2) := by
  have hseed := prove_claim_4
  rw [← sameSize (by norm_num : 1 ≤ 1) n]
  exact auxNumberDec n

theorem auxCoeffPop (n : ℕ) :
    (popularity (decreasing 1) true (n + 6) : ℤ)
      - 4 * (popularity (decreasing 1) true (n + 5) : ℤ)
      + 4 * (popularity (decreasing 1) true (n + 4) : ℤ)
      + 2 * (popularity (decreasing 1) true (n + 3) : ℤ)
      - 4 * (popularity (decreasing 1) true (n + 2) : ℤ)
      + (popularity (decreasing 1) true n : ℤ) = 0 := by
  have h9 := (prove_claim_9 1 (by norm_num)).1
  norm_num at h9
  rw [show (PowerSeries.X : PowerSeries ℤ) * (1 - PowerSeries.X + PowerSeries.X ^ 2 - 2 * PowerSeries.X ^ 2 + PowerSeries.X ^ 4)
      = PowerSeries.X ^ 1 - PowerSeries.X ^ 2 - PowerSeries.X ^ 3 + PowerSeries.X ^ 5 by ring] at h9
  have hc := congrArg (PowerSeries.coeff (n + 6)) h9
  rw [show (1 - 2 * PowerSeries.X + PowerSeries.X ^ 3) ^ 2 * popGen (decreasing 1) true
      = popGen (decreasing 1) true
        - 4 * (PowerSeries.X * popGen (decreasing 1) true)
        + 4 * (PowerSeries.X ^ 2 * popGen (decreasing 1) true)
        + 2 * (PowerSeries.X ^ 3 * popGen (decreasing 1) true)
        - 4 * (PowerSeries.X ^ 4 * popGen (decreasing 1) true)
        + PowerSeries.X ^ 6 * popGen (decreasing 1) true by ring] at hc
  simp [popGen, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_X, PowerSeries.coeff_X_pow] at hc
  omega

theorem auxCoeffPopInit (k : ℕ) (hk : k ≤ 5) :
    (popularity (decreasing 1) true k : ℤ)
      = [0, 1, 3, 7, 14, 27].getD k 0 := by
  have h9 := (prove_claim_9 1 (by norm_num)).1
  have hcoeff : ∀ m : ℕ, m ≤ 5 →
      (popularity (decreasing 1) true m : ℤ)
        - 4 * (if 1 ≤ m then (popularity (decreasing 1) true (m - 1) : ℤ) else 0)
        + 4 * (if 2 ≤ m then (popularity (decreasing 1) true (m - 2) : ℤ) else 0)
        + 2 * (if 3 ≤ m then (popularity (decreasing 1) true (m - 3) : ℤ) else 0)
        - 4 * (if 4 ≤ m then (popularity (decreasing 1) true (m - 4) : ℤ) else 0)
        = [0, 1, -1, -1, 0, 1].getD m 0 := by
    intro m hm
    norm_num at h9
    rw [show (PowerSeries.X : PowerSeries ℤ) * (1 - PowerSeries.X + PowerSeries.X ^ 2 - 2 * PowerSeries.X ^ 2 + PowerSeries.X ^ 4)
        = PowerSeries.X ^ 1 - PowerSeries.X ^ 2 - PowerSeries.X ^ 3 + PowerSeries.X ^ 5 by ring] at h9
    have hc := congrArg (PowerSeries.coeff m) h9
    rw [show (1 - 2 * PowerSeries.X + PowerSeries.X ^ 3) ^ 2 * popGen (decreasing 1) true
        = popGen (decreasing 1) true
          - 4 * (PowerSeries.X * popGen (decreasing 1) true)
          + 4 * (PowerSeries.X ^ 2 * popGen (decreasing 1) true)
          + 2 * (PowerSeries.X ^ 3 * popGen (decreasing 1) true)
          - 4 * (PowerSeries.X ^ 4 * popGen (decreasing 1) true)
          + PowerSeries.X ^ 6 * popGen (decreasing 1) true by ring] at hc
    interval_cases m <;> simp [popGen, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_X, PowerSeries.coeff_X_pow] at hc ⊢ <;> omega
  interval_cases k
  · have h := hcoeff 0 (by norm_num)
    norm_num at h ⊢
    omega
  · have h0 := hcoeff 0 (by norm_num)
    have h := hcoeff 1 (by norm_num)
    norm_num at h0 h ⊢
    omega
  · have h0 := hcoeff 0 (by norm_num)
    have h1 := hcoeff 1 (by norm_num)
    have h := hcoeff 2 (by norm_num)
    norm_num at h0 h1 h ⊢
    omega
  · have h0 := hcoeff 0 (by norm_num)
    have h1 := hcoeff 1 (by norm_num)
    have h2 := hcoeff 2 (by norm_num)
    have h := hcoeff 3 (by norm_num)
    norm_num at h0 h1 h2 h ⊢
    omega
  · have h0 := hcoeff 0 (by norm_num)
    have h1 := hcoeff 1 (by norm_num)
    have h2 := hcoeff 2 (by norm_num)
    have h3 := hcoeff 3 (by norm_num)
    have h := hcoeff 4 (by norm_num)
    norm_num at h0 h1 h2 h3 h ⊢
    omega
  · have h0 := hcoeff 0 (by norm_num)
    have h1 := hcoeff 1 (by norm_num)
    have h2 := hcoeff 2 (by norm_num)
    have h3 := hcoeff 3 (by norm_num)
    have h4 := hcoeff 4 (by norm_num)
    have h := hcoeff 5 (by norm_num)
    norm_num at h0 h1 h2 h3 h4 h ⊢
    omega

theorem auxRootRec (r α β : ℝ) (hr : r ^ 2 = r + 1) (n : ℕ) :
    (α * (n + 6) + β) * r ^ (n + 6)
      - 4 * ((α * (n + 5) + β) * r ^ (n + 5))
      + 4 * ((α * (n + 4) + β) * r ^ (n + 4))
      + 2 * ((α * (n + 3) + β) * r ^ (n + 3))
      - 4 * ((α * (n + 2) + β) * r ^ (n + 2))
      + (α * n + β) * r ^ n = 0 := by
  have h3 : r ^ 3 = 2 * r + 1 := by rw [pow_succ, hr]; linear_combination hr
  have h4 : r ^ 4 = 3 * r + 2 := by rw [pow_succ, h3]; linear_combination 2 * hr
  have h5 : r ^ 5 = 5 * r + 3 := by rw [pow_succ, h4]; linear_combination 3 * hr
  have h6 : r ^ 6 = 8 * r + 5 := by rw [pow_succ, h5]; linear_combination 5 * hr
  rw [pow_add, pow_add, pow_add, pow_add, pow_add, h6, h5, h4, h3, hr]
  push_cast
  ring

theorem auxPopDecFormula (n : ℕ) :
    (popularity (decreasing 1) true n : ℝ)
      = ((Real.goldenRatio / 5) * n + (1 / 2 + 9 * Real.sqrt 5 / 50))
          * Real.goldenRatio ^ n
        + ((Real.goldenConj / 5) * n + (1 / 2 - 9 * Real.sqrt 5 / 50))
          * Real.goldenConj ^ n - 1 := by
  have hinit : ∀ k : ℕ, k ≤ 5 →
      (popularity (decreasing 1) true k : ℝ)
        = ((Real.goldenRatio / 5) * k + (1 / 2 + 9 * Real.sqrt 5 / 50))
            * Real.goldenRatio ^ k
          + ((Real.goldenConj / 5) * k + (1 / 2 - 9 * Real.sqrt 5 / 50))
            * Real.goldenConj ^ k - 1 := by
    intro k hk
    have hval := auxCoeffPopInit k hk
    have hvalR : (popularity (decreasing 1) true k : ℝ)
        = ([0, 1, 3, 7, 14, 27].getD k 0 : ℤ) := by exact_mod_cast hval
    have hsqrt2 : (Real.sqrt 5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    have hsqrt4 : (Real.sqrt 5) ^ 4 = 25 := by
      calc (Real.sqrt 5) ^ 4 = ((Real.sqrt 5) ^ 2) ^ 2 := by ring
        _ = 25 := by rw [hsqrt2]; norm_num
    have hsqrt6 : (Real.sqrt 5) ^ 6 = 125 := by
      calc (Real.sqrt 5) ^ 6 = ((Real.sqrt 5) ^ 2) ^ 3 := by ring
        _ = 125 := by rw [hsqrt2]; norm_num
    interval_cases k <;> norm_num at hvalR ⊢ <;> rw [hvalR] <;>
      norm_num [Real.goldenRatio, Real.goldenConj] <;>
      ring_nf <;> norm_num [Real.sq_sqrt, hsqrt4, hsqrt6]
  have key : ∀ n : ℕ,
      (popularity (decreasing 1) true n : ℝ)
        = ((Real.goldenRatio / 5) * n + (1 / 2 + 9 * Real.sqrt 5 / 50))
            * Real.goldenRatio ^ n
          + ((Real.goldenConj / 5) * n + (1 / 2 - 9 * Real.sqrt 5 / 50))
            * Real.goldenConj ^ n - 1
      ∧ (popularity (decreasing 1) true (n + 1) : ℝ)
        = ((Real.goldenRatio / 5) * ((n + 1 : ℕ) : ℝ) + (1 / 2 + 9 * Real.sqrt 5 / 50))
            * Real.goldenRatio ^ (n + 1)
          + ((Real.goldenConj / 5) * ((n + 1 : ℕ) : ℝ) + (1 / 2 - 9 * Real.sqrt 5 / 50))
            * Real.goldenConj ^ (n + 1) - 1
      ∧ (popularity (decreasing 1) true (n + 2) : ℝ)
        = ((Real.goldenRatio / 5) * ((n + 2 : ℕ) : ℝ) + (1 / 2 + 9 * Real.sqrt 5 / 50))
            * Real.goldenRatio ^ (n + 2)
          + ((Real.goldenConj / 5) * ((n + 2 : ℕ) : ℝ) + (1 / 2 - 9 * Real.sqrt 5 / 50))
            * Real.goldenConj ^ (n + 2) - 1
      ∧ (popularity (decreasing 1) true (n + 3) : ℝ)
        = ((Real.goldenRatio / 5) * ((n + 3 : ℕ) : ℝ) + (1 / 2 + 9 * Real.sqrt 5 / 50))
            * Real.goldenRatio ^ (n + 3)
          + ((Real.goldenConj / 5) * ((n + 3 : ℕ) : ℝ) + (1 / 2 - 9 * Real.sqrt 5 / 50))
            * Real.goldenConj ^ (n + 3) - 1
      ∧ (popularity (decreasing 1) true (n + 4) : ℝ)
        = ((Real.goldenRatio / 5) * ((n + 4 : ℕ) : ℝ) + (1 / 2 + 9 * Real.sqrt 5 / 50))
            * Real.goldenRatio ^ (n + 4)
          + ((Real.goldenConj / 5) * ((n + 4 : ℕ) : ℝ) + (1 / 2 - 9 * Real.sqrt 5 / 50))
            * Real.goldenConj ^ (n + 4) - 1
      ∧ (popularity (decreasing 1) true (n + 5) : ℝ)
        = ((Real.goldenRatio / 5) * ((n + 5 : ℕ) : ℝ) + (1 / 2 + 9 * Real.sqrt 5 / 50))
            * Real.goldenRatio ^ (n + 5)
          + ((Real.goldenConj / 5) * ((n + 5 : ℕ) : ℝ) + (1 / 2 - 9 * Real.sqrt 5 / 50))
            * Real.goldenConj ^ (n + 5) - 1 := by
    intro n
    induction n with
    | zero =>
      refine ⟨hinit 0 (by norm_num), hinit 1 (by norm_num), hinit 2 (by norm_num),
        hinit 3 (by norm_num), hinit 4 (by norm_num), hinit 5 (by norm_num)⟩
    | succ n ih =>
      refine ⟨ih.2.1, ih.2.2.1, ih.2.2.2.1, ih.2.2.2.2.1, ih.2.2.2.2.2, ?_⟩
      have hrecZ := auxCoeffPop n
      have hrec : (popularity (decreasing 1) true (n + 6) : ℝ)
          = 4 * (popularity (decreasing 1) true (n + 5) : ℝ)
            - 4 * (popularity (decreasing 1) true (n + 4) : ℝ)
            - 2 * (popularity (decreasing 1) true (n + 3) : ℝ)
            + 4 * (popularity (decreasing 1) true (n + 2) : ℝ)
            - (popularity (decreasing 1) true n : ℝ) := by
        have hcast : ((popularity (decreasing 1) true (n + 6) : ℤ) : ℝ)
            = 4 * (popularity (decreasing 1) true (n + 5) : ℝ)
              - 4 * (popularity (decreasing 1) true (n + 4) : ℝ)
              - 2 * (popularity (decreasing 1) true (n + 3) : ℝ)
              + 4 * (popularity (decreasing 1) true (n + 2) : ℝ)
              - (popularity (decreasing 1) true n : ℝ) := by
          exact_mod_cast (by omega : (popularity (decreasing 1) true (n + 6) : ℤ)
            = 4 * (popularity (decreasing 1) true (n + 5) : ℤ)
              - 4 * (popularity (decreasing 1) true (n + 4) : ℤ)
              - 2 * (popularity (decreasing 1) true (n + 3) : ℤ)
              + 4 * (popularity (decreasing 1) true (n + 2) : ℤ)
              - (popularity (decreasing 1) true n : ℤ))
        simpa using hcast
      have hphi := auxRootRec Real.goldenRatio (Real.goldenRatio / 5)
        (1 / 2 + 9 * Real.sqrt 5 / 50) Real.goldenRatio_sq n
      have hpsi := auxRootRec Real.goldenConj (Real.goldenConj / 5)
        (1 / 2 - 9 * Real.sqrt 5 / 50) Real.goldenConj_sq n
      rw [show n + 1 + 5 = n + 6 by omega]
      push_cast
      push_cast at ih hphi hpsi
      linarith [hrec, ih.1, ih.2.2.1, ih.2.2.2.1, ih.2.2.2.2.1, ih.2.2.2.2.2, hphi, hpsi]
  exact (key n).1

theorem auxAvoidPopEq :
    (1 - 2 * PowerSeries.X + PowerSeries.X ^ 3) * popGen (avoid 1) true
      + (-PowerSeries.X + 2 * PowerSeries.X ^ 3) * countSeries (avoid 1)
      = -2 * PowerSeries.X ^ 2 := by
  have eq := congrArg jet (binaryF (marked true false) (marked true true) 1)
  simp only [map_sub, map_add, map_mul, map_pow, map_one, jetSeries, jetX, jetC] at eq
  have s := congrArg TrivSqZeroExt.snd eq
  simp [marked, fp, sp, TrivSqZeroExt.snd_pow, TrivSqZeroExt.fst_pow,
    smul_eq_mul, nsmul_eq_mul] at s
  linear_combination s

theorem auxAvoidCoeff (n : ℕ) :
    (popularity (avoid 1) true (n + 3) : ℤ)
      - 2 * (popularity (avoid 1) true (n + 2) : ℤ)
      + (popularity (avoid 1) true n : ℤ)
      - (number (avoid 1) (n + 2) : ℤ)
      + 2 * (number (avoid 1) n : ℤ) = 0 := by
  have h := auxAvoidPopEq
  rw [show (1 - 2 * PowerSeries.X + PowerSeries.X ^ 3) * popGen (avoid 1) true
        + (-PowerSeries.X + 2 * PowerSeries.X ^ 3) * countSeries (avoid 1)
      = popGen (avoid 1) true
        - 2 * (PowerSeries.X * popGen (avoid 1) true)
        + PowerSeries.X ^ 3 * popGen (avoid 1) true
        - (PowerSeries.X * countSeries (avoid 1))
        + 2 * (PowerSeries.X ^ 3 * countSeries (avoid 1)) by ring] at h
  have hc := congrArg (PowerSeries.coeff (n + 3)) h
  simp [popGen, countSeries, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_X,
    PowerSeries.coeff_X_pow] at hc
  omega

theorem auxAvoidPopInit (k : ℕ) (hk : k ≤ 2) :
    popularity (avoid 1) true k = [0, 1, 2].getD k 0 := by
  have h := auxAvoidPopEq
  rw [show (1 - 2 * PowerSeries.X + PowerSeries.X ^ 3) * popGen (avoid 1) true
        + (-PowerSeries.X + 2 * PowerSeries.X ^ 3) * countSeries (avoid 1)
      = popGen (avoid 1) true
        - 2 * (PowerSeries.X * popGen (avoid 1) true)
        + PowerSeries.X ^ 3 * popGen (avoid 1) true
        - (PowerSeries.X * countSeries (avoid 1))
        + 2 * (PowerSeries.X ^ 3 * countSeries (avoid 1)) by ring] at h
  have hc0 := congrArg (PowerSeries.coeff 0) h
  have hc1 := congrArg (PowerSeries.coeff 1) h
  have hc2 := congrArg (PowerSeries.coeff 2) h
  simp [popGen, countSeries, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_X,
    PowerSeries.coeff_X_pow] at hc0 hc1 hc2
  rw [auxNumberAvoid 0] at hc1
  rw [auxNumberAvoid 1] at hc2
  norm_num at hc0 hc1 hc2
  interval_cases k <;> norm_num <;> omega

theorem auxAvoidPopRec (n : ℕ) :
    popularity (avoid 1) true (n + 2)
      = popularity (avoid 1) true (n + 1) + popularity (avoid 1) true n
        + Nat.fib (n + 2) := by
  induction n with
  | zero =>
    rw [auxAvoidPopInit 2 (by norm_num), auxAvoidPopInit 1 (by norm_num),
      auxAvoidPopInit 0 (by norm_num)]
    norm_num
  | succ n ih =>
    have hc := auxAvoidCoeff n
    rw [auxNumberAvoid (n + 2), auxNumberAvoid n, show n + 2 + 2 = n + 4 by omega] at hc
    have hfib : Nat.fib (n + 4) = Nat.fib (n + 2) + Nat.fib (n + 3) := by
      rw [show n + 4 = (n + 2) + 2 by omega, Nat.fib_add_two]
    rw [show n + 1 + 2 = n + 3 by omega, show n + 1 + 1 = n + 2 by omega]
    omega

theorem auxFibBinet (n : ℕ) :
    (Nat.fib n : ℝ)
      = (Real.goldenRatio ^ n - Real.goldenConj ^ n) / Real.sqrt 5 := by
  have key : ∀ n : ℕ,
      (Nat.fib n : ℝ)
        = (Real.goldenRatio ^ n - Real.goldenConj ^ n) / Real.sqrt 5
      ∧ (Nat.fib (n + 1) : ℝ)
        = (Real.goldenRatio ^ (n + 1) - Real.goldenConj ^ (n + 1)) / Real.sqrt 5 := by
    intro n
    induction n with
    | zero =>
      constructor
      · norm_num
      · norm_num [Real.goldenRatio_sub_goldenConj,
          Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 5)]
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      have hfib : Nat.fib (n + 2) = Nat.fib n + Nat.fib (n + 1) := by
        rw [Nat.fib_add_two]
      have hφ : Real.goldenRatio ^ (n + 2)
          = Real.goldenRatio ^ n + Real.goldenRatio ^ (n + 1) := by
        rw [pow_add, Real.goldenRatio_sq, pow_add]
        ring
      have hψ : Real.goldenConj ^ (n + 2)
          = Real.goldenConj ^ n + Real.goldenConj ^ (n + 1) := by
        rw [pow_add, Real.goldenConj_sq, pow_add]
        ring
      rw [show n + 1 + 1 = n + 2 by omega, hfib]
      push_cast
      rw [ih.1, ih.2, hφ, hψ]
      ring
  exact (key n).1

theorem auxAvoidFormulaRec (n : ℕ) :
    ((Real.goldenRatio / 5) * ((n + 2 : ℕ) : ℝ) + 2 * Real.sqrt 5 / 25)
        * Real.goldenRatio ^ (n + 2)
      + ((Real.goldenConj / 5) * ((n + 2 : ℕ) : ℝ) - 2 * Real.sqrt 5 / 25)
        * Real.goldenConj ^ (n + 2)
    = (((Real.goldenRatio / 5) * ((n + 1 : ℕ) : ℝ) + 2 * Real.sqrt 5 / 25)
        * Real.goldenRatio ^ (n + 1)
      + ((Real.goldenConj / 5) * ((n + 1 : ℕ) : ℝ) - 2 * Real.sqrt 5 / 25)
        * Real.goldenConj ^ (n + 1))
      + (((Real.goldenRatio / 5) * n + 2 * Real.sqrt 5 / 25)
        * Real.goldenRatio ^ n
      + ((Real.goldenConj / 5) * n - 2 * Real.sqrt 5 / 25)
        * Real.goldenConj ^ n)
      + (Nat.fib (n + 2) : ℝ) := by
  rw [auxFibBinet]
  have hcφ : (3 * Real.goldenRatio + 1) / 5
      = (Real.goldenRatio + 1) / Real.sqrt 5 := by
    norm_num [Real.goldenRatio]
    field_simp
    ring_nf
    norm_num [Real.sq_sqrt]
    ring
  have hcψ : (3 * Real.goldenConj + 1) / 5
      = -(Real.goldenConj + 1) / Real.sqrt 5 := by
    norm_num [Real.goldenConj]
    field_simp
    ring_nf
    norm_num [Real.sq_sqrt]
    ring
  have hφ2 : Real.goldenRatio ^ (n + 2)
      = (Real.goldenRatio + 1) * Real.goldenRatio ^ n := by
    rw [pow_add, Real.goldenRatio_sq]; ring
  have hψ2 : Real.goldenConj ^ (n + 2)
      = (Real.goldenConj + 1) * Real.goldenConj ^ n := by
    rw [pow_add, Real.goldenConj_sq]; ring
  have hφ1 : Real.goldenRatio ^ (n + 1)
      = Real.goldenRatio * Real.goldenRatio ^ n := by
    rw [pow_add]; ring
  have hψ1 : Real.goldenConj ^ (n + 1)
      = Real.goldenConj * Real.goldenConj ^ n := by
    rw [pow_add]; ring
  have hsqrt2 : (Real.sqrt 5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hDφ : ((Real.goldenRatio / 5) * ((n + 2 : ℕ) : ℝ) + 2 * Real.sqrt 5 / 25)
        * (Real.goldenRatio + 1)
      - ((Real.goldenRatio / 5) * ((n + 1 : ℕ) : ℝ) + 2 * Real.sqrt 5 / 25)
        * Real.goldenRatio
      - ((Real.goldenRatio / 5) * n + 2 * Real.sqrt 5 / 25)
      = (Real.goldenRatio + 1) / Real.sqrt 5 := by
    push_cast
    linear_combination (((n : ℝ) + 2) / 5) * Real.goldenRatio_sq + hcφ
      - (((n : ℝ) + 1) / 20) * hsqrt2
  have hDψ : ((Real.goldenConj / 5) * ((n + 2 : ℕ) : ℝ) - 2 * Real.sqrt 5 / 25)
        * (Real.goldenConj + 1)
      - ((Real.goldenConj / 5) * ((n + 1 : ℕ) : ℝ) - 2 * Real.sqrt 5 / 25)
        * Real.goldenConj
      - ((Real.goldenConj / 5) * n - 2 * Real.sqrt 5 / 25)
      = -(Real.goldenConj + 1) / Real.sqrt 5 := by
    push_cast
    linear_combination (((n : ℝ) + 2) / 5) * Real.goldenConj_sq + hcψ
      - (((n : ℝ) + 1) / 20) * hsqrt2
  rw [hφ2, hψ2, hφ1, hψ1]
  have eφ := congrArg (· * Real.goldenRatio ^ n) hDφ
  have eψ := congrArg (· * Real.goldenConj ^ n) hDψ
  push_cast at eφ eψ ⊢
  linear_combination eφ + eψ

theorem auxPopAvoidFormula (n : ℕ) :
    (popularity (avoid 1) true n : ℝ)
      = ((Real.goldenRatio / 5) * n + 2 * Real.sqrt 5 / 25)
          * Real.goldenRatio ^ n
        + ((Real.goldenConj / 5) * n - 2 * Real.sqrt 5 / 25)
          * Real.goldenConj ^ n := by
  have hinit : ∀ k : ℕ, k ≤ 1 →
      (popularity (avoid 1) true k : ℝ)
        = ((Real.goldenRatio / 5) * k + 2 * Real.sqrt 5 / 25)
            * Real.goldenRatio ^ k
          + ((Real.goldenConj / 5) * k - 2 * Real.sqrt 5 / 25)
            * Real.goldenConj ^ k := by
    intro k hk
    have hval := auxAvoidPopInit k (by omega)
    have hsqrt2 : (Real.sqrt 5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    interval_cases k <;> norm_num at hval ⊢ <;> rw [hval] <;>
      norm_num [Real.goldenRatio, Real.goldenConj] <;>
      ring_nf <;> norm_num [Real.sq_sqrt, hsqrt2] <;> ring
  have key : ∀ n : ℕ,
      (popularity (avoid 1) true n : ℝ)
        = ((Real.goldenRatio / 5) * n + 2 * Real.sqrt 5 / 25)
            * Real.goldenRatio ^ n
          + ((Real.goldenConj / 5) * n - 2 * Real.sqrt 5 / 25)
            * Real.goldenConj ^ n
      ∧ (popularity (avoid 1) true (n + 1) : ℝ)
        = ((Real.goldenRatio / 5) * ((n + 1 : ℕ) : ℝ) + 2 * Real.sqrt 5 / 25)
            * Real.goldenRatio ^ (n + 1)
          + ((Real.goldenConj / 5) * ((n + 1 : ℕ) : ℝ) - 2 * Real.sqrt 5 / 25)
            * Real.goldenConj ^ (n + 1) := by
    intro n
    induction n with
    | zero =>
      exact ⟨hinit 0 (by norm_num), hinit 1 (by norm_num)⟩
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      have hrec := auxAvoidPopRec n
      have hrecR : (popularity (avoid 1) true (n + 2) : ℝ)
          = (popularity (avoid 1) true (n + 1) : ℝ)
            + (popularity (avoid 1) true n : ℝ) + (Nat.fib (n + 2) : ℝ) := by
        exact_mod_cast hrec
      rw [show n + 1 + 1 = n + 2 by omega, hrecR, ih.1, ih.2]
      exact (auxAvoidFormulaRec n).symm
  exact (key n).1



theorem auxFreqLimit (B D E : ℝ) :
    Tendsto (fun n : ℕ =>
      (((Real.goldenRatio / 5) * n + B) * Real.goldenRatio ^ n
        + ((Real.goldenConj / 5) * n + D) * Real.goldenConj ^ n + E)
        / ((n : ℝ) * (Nat.fib (n + 2) : ℝ)))
      atTop (nhds ((2 - Real.goldenRatio) / (3 - Real.goldenRatio))) := by
  have hφpos : 0 < Real.goldenRatio := Real.goldenRatio_pos
  have hφne : Real.goldenRatio ≠ 0 := ne_of_gt hφpos
  have hφgt1 : 1 < Real.goldenRatio := Real.one_lt_goldenRatio
  have hspos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have hsne : Real.sqrt 5 ≠ 0 := ne_of_gt hspos
  have hslt : Real.sqrt 5 < 3 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hψabs : |Real.goldenConj| < 1 := by
    rw [abs_of_neg Real.goldenConj_neg]
    norm_num [Real.goldenConj]
    linarith
  have hrAbs : |Real.goldenConj / Real.goldenRatio| < 1 := by
    rw [abs_div, abs_of_pos hφpos]
    exact (div_lt_one hφpos).mpr (lt_trans hψabs hφgt1)
  have hrLim : Tendsto (fun n : ℕ => (Real.goldenConj / Real.goldenRatio) ^ n)
      atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_abs_lt_one hrAbs
  have hInvLim : Tendsto (fun n : ℕ => 1 / (n : ℝ)) atTop (nhds 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have hB : Tendsto (fun n : ℕ => B / (n : ℝ)) atTop (nhds 0) := by
    have h : Tendsto (fun n : ℕ => B * (1 / (n : ℝ))) atTop (nhds (B * 0)) :=
      tendsto_const_nhds.mul hInvLim
    simpa [div_eq_mul_inv] using h
  have hD : Tendsto (fun n : ℕ => D / (n : ℝ)) atTop (nhds 0) := by
    have h : Tendsto (fun n : ℕ => D * (1 / (n : ℝ))) atTop (nhds (D * 0)) :=
      tendsto_const_nhds.mul hInvLim
    simpa [div_eq_mul_inv] using h
  have hE : Tendsto (fun n : ℕ => E / (n : ℝ)) atTop (nhds 0) := by
    have h : Tendsto (fun n : ℕ => E * (1 / (n : ℝ))) atTop (nhds (E * 0)) :=
      tendsto_const_nhds.mul hInvLim
    simpa [div_eq_mul_inv] using h
  have hψterm : Tendsto
      (fun n : ℕ => ((Real.goldenConj / 5) + D / (n : ℝ))
        * (Real.goldenConj / Real.goldenRatio) ^ n)
      atTop (nhds 0) := by
    have h : Tendsto
        (fun n : ℕ => ((Real.goldenConj / 5) + D / (n : ℝ))
          * (Real.goldenConj / Real.goldenRatio) ^ n)
        atTop (nhds ((Real.goldenConj / 5 + 0) * 0)) :=
      (tendsto_const_nhds.add hD).mul hrLim
    simpa using h
  have hEterm : Tendsto
      (fun n : ℕ => E / ((n : ℝ) * Real.goldenRatio ^ n))
      atTop (nhds 0) := by
    have hφinvAbs : |Real.goldenRatio⁻¹| < 1 := by
      rw [abs_inv, abs_of_pos hφpos]
      exact inv_lt_one_of_one_lt₀ hφgt1
    have hpow : Tendsto (fun n : ℕ => (Real.goldenRatio⁻¹) ^ n)
        atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_abs_lt_one hφinvAbs
    have h := hE.mul hpow
    refine Tendsto.congr' ?_ (by simpa only [zero_mul] using h)
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    rw [inv_pow, div_eq_mul_inv, div_eq_mul_inv, mul_inv]
    ring
  have hNumLim : Tendsto
      (fun n : ℕ => Real.goldenRatio / 5 + B / (n : ℝ)
        + ((Real.goldenConj / 5) + D / (n : ℝ))
          * (Real.goldenConj / Real.goldenRatio) ^ n
        + E / ((n : ℝ) * Real.goldenRatio ^ n))
      atTop (nhds (Real.goldenRatio / 5)) := by
    have h : Tendsto
        (fun n : ℕ => Real.goldenRatio / 5 + B / (n : ℝ)
          + ((Real.goldenConj / 5) + D / (n : ℝ))
            * (Real.goldenConj / Real.goldenRatio) ^ n
          + E / ((n : ℝ) * Real.goldenRatio ^ n))
        atTop (nhds (((Real.goldenRatio / 5 + 0) + 0) + 0)) :=
      ((tendsto_const_nhds.add hB).add hψterm).add hEterm
    simpa using h
  have hDenLim : Tendsto
      (fun n : ℕ => ((Real.goldenRatio + 1)
        - (Real.goldenConj + 1) * (Real.goldenConj / Real.goldenRatio) ^ n)
        / Real.sqrt 5)
      atTop (nhds ((Real.goldenRatio + 1) / Real.sqrt 5)) := by
    have h : Tendsto
        (fun n : ℕ => ((Real.goldenRatio + 1)
          - (Real.goldenConj + 1) * (Real.goldenConj / Real.goldenRatio) ^ n)
          / Real.sqrt 5)
        atTop (nhds (((Real.goldenRatio + 1) - (Real.goldenConj + 1) * 0)
          / Real.sqrt 5)) :=
      (tendsto_const_nhds.sub (tendsto_const_nhds.mul hrLim)).div_const
        (Real.sqrt 5)
    simpa using h
  have hDenNe : (Real.goldenRatio + 1) / Real.sqrt 5 ≠ 0 :=
    div_ne_zero (by linarith) hsne
  have hQLim := hNumLim.div hDenLim hDenNe
  have htarget : (Real.goldenRatio / 5)
        / ((Real.goldenRatio + 1) / Real.sqrt 5)
      = (2 - Real.goldenRatio) / (3 - Real.goldenRatio) := by
    have h5s : (5 : ℝ) - Real.sqrt 5 ≠ 0 := by linarith
    have h3s : (3 : ℝ) + Real.sqrt 5 ≠ 0 := by linarith
    have hsqrt3 : (Real.sqrt 5) ^ 3 = 5 * Real.sqrt 5 := by
      calc (Real.sqrt 5) ^ 3 = (Real.sqrt 5) ^ 2 * Real.sqrt 5 := by ring
        _ = 5 * Real.sqrt 5 := by rw [Real.sq_sqrt (by norm_num)]
    norm_num [Real.goldenRatio]
    field_simp [h5s, h3s, hsne]
    ring_nf
    field_simp [h5s]
    ring_nf
    norm_num [Real.sq_sqrt, hsqrt3] <;> ring
  rw [htarget] at hQLim
  have hQLim' : Tendsto
      (fun n : ℕ => (Real.goldenRatio / 5 + B / (n : ℝ)
        + ((Real.goldenConj / 5) + D / (n : ℝ))
          * (Real.goldenConj / Real.goldenRatio) ^ n
        + E / ((n : ℝ) * Real.goldenRatio ^ n))
        / (((Real.goldenRatio + 1)
          - (Real.goldenConj + 1) * (Real.goldenConj / Real.goldenRatio) ^ n)
          / Real.sqrt 5))
      atTop (nhds ((2 - Real.goldenRatio) / (3 - Real.goldenRatio))) := by
    simpa only [Pi.div_def] using hQLim
  refine Tendsto.congr' ?_ hQLim'
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hφ2 : Real.goldenRatio ^ (n + 2)
      = (Real.goldenRatio + 1) * Real.goldenRatio ^ n := by
    rw [pow_add, Real.goldenRatio_sq]; ring
  have hψ2 : Real.goldenConj ^ (n + 2)
      = (Real.goldenConj + 1) * Real.goldenConj ^ n := by
    rw [pow_add, Real.goldenConj_sq]; ring
  have hfib : (Nat.fib (n + 2) : ℝ)
      = ((Real.goldenRatio + 1) * Real.goldenRatio ^ n
        - (Real.goldenConj + 1) * Real.goldenConj ^ n) / Real.sqrt 5 := by
    rw [auxFibBinet, hφ2, hψ2]
  rw [hfib, div_pow]
  field_simp [hnR, hφne, hsne]

theorem prove_claim_10 : claim_10 := by
  show Tendsto (freq (decreasing 1)) atTop
        (nhds ((2 - Real.goldenRatio) / (3 - Real.goldenRatio)))
      ∧ Tendsto (freq (avoid 1)) atTop
        (nhds ((2 - Real.goldenRatio) / (3 - Real.goldenRatio)))
  constructor
  · have h := auxFreqLimit (1 / 2 + 9 * Real.sqrt 5 / 50)
      (1 / 2 - 9 * Real.sqrt 5 / 50) (-1)
    refine Tendsto.congr' ?_ h
    filter_upwards with n
    unfold freq
    rw [auxNumberDec, auxPopDecFormula]
    congr 1 <;> ring
  · have h := auxFreqLimit (2 * Real.sqrt 5 / 25) (-2 * Real.sqrt 5 / 25) 0
    refine Tendsto.congr' ?_ h
    filter_upwards with n
    unfold freq
    rw [auxNumberAvoid, auxPopAvoidFormula]
    congr 1 <;> ring

end Sub.S9560
