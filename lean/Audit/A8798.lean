import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Nat.Factorization.Basic

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A8798

open scoped Classical
open Finset

def okP (P : Set ℕ) (n : ℕ) : Prop := ∀ p : ℕ, Nat.Prime p → p ∣ n → p ∈ P
noncomputable def valP (P : Set ℕ) (d : ℕ) : ℝ := if okP P d then (ArithmeticFunction.moebius d : ℝ) else 0

theorem cancel28 (P : Set ℕ) (n : ℕ) (hn : 0 < n) :
    (∑ d ∈ n.divisors, valP P d) = if okP Pᶜ n then (1 : ℝ) else 0 := by
  classical
  let u : ArithmeticFunction ℝ :=
    ⟨fun d => if d ≠ 0 ∧ okP P d then 1 else 0, by simp⟩
  have hu (d : ℕ) : u d = if d ≠ 0 ∧ okP P d then 1 else 0 := rfl
  have hm : u.IsMultiplicative := by
    constructor
    · exact (hu 1).trans (ite_eq_left ⟨one_ne_zero,
        fun p hp hd => (hp.not_dvd_one hd).elim⟩)
    · intro a b _
      have h : okP P (a * b) ↔ okP P a ∧ okP P b := by
        constructor
        · exact fun e => ⟨fun p hp hpa => e p hp (dvd_mul_of_dvd_left hpa b),
            fun p hp hpb => e p hp (dvd_mul_of_dvd_right hpb a)⟩
        · intro e p hp hpd
          exact (hp.dvd_mul.mp hpd).elim (e.1 p hp) (e.2 p hp)
      have cond : a * b ≠ 0 ∧ okP P (a * b) ↔ (a ≠ 0 ∧ okP P a) ∧ (b ≠ 0 ∧ okP P b) := by
        rw [mul_ne_zero_iff,h]
        exact and_and_and_comm
      simp only [hu,cond]
      by_cases h₁ : a ≠ 0 ∧ okP P a
      · rw [ite_eq_left h₁,one_mul]
        by_cases h₂ : b ≠ 0 ∧ okP P b
        · rw [ite_eq_left h₂, ite_eq_left (And.intro h₁ h₂)]
        · rw [ite_eq_right h₂,ite_eq_right (fun e => h₂ e.2)]
      · rw [ite_eq_right h₁,zero_mul,ite_eq_right (fun e => h₁ e.1)]
  have hprime (p : ℕ) (hp : p.Prime) : okP P p ↔ p ∈ P :=
    ⟨fun h => h p hp dvd_rfl, fun h q hq hd => ((Nat.prime_dvd_prime_iff_eq hq hp).mp hd).symm ▸ h⟩
  trans ∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℝ) * u d
  · refine Finset.sum_congr rfl fun d hd => ?_
    rw [hu]
    simp [valP, (Nat.pos_of_mem_divisors hd).ne']
  rw [← ArithmeticFunction.IsMultiplicative.prodPrimeFactors_one_sub u hm hn.ne']
  split
  · next h =>
    refine Finset.prod_eq_one fun p hp => ?_
    obtain ⟨hpr,hd,_⟩ := Nat.mem_primeFactors.mp hp
    rw [hu, ite_eq_right (fun hx => h p hpr hd ((hprime p hpr).mp hx.2)), sub_zero]
  · next h =>
    have ex : ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ p ∈ P := by
      by_contra bad
      exact h fun p hp hd hin => bad ⟨p,hp,hd,hin⟩
    obtain ⟨p,hpr,hd,hP⟩ := ex
    refine Finset.prod_eq_zero (Nat.mem_primeFactors.mpr ⟨hpr,hd,hn.ne'⟩) ?_
    rw [hu, ite_eq_left ⟨hpr.ne_zero,(hprime p hpr).mpr hP⟩, sub_self]

theorem swap28 (v : ℕ → ℝ) (N : ℕ) :
    (∑ n ∈ Finset.Icc 1 N, ∑ d ∈ n.divisors, v d) =
      ∑ d ∈ Finset.Icc 1 N, v d * ((N / d : ℕ) : ℝ) := by
  have inner (n : ℕ) (hn : n ∈ Finset.Icc 1 N) :
      (∑ d ∈ n.divisors, v d) = ∑ d ∈ Finset.Icc 1 N, if d ∣ n then v d else 0 := by
    obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp hn
    have hn0 : 0 < n := lo
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext d
    rw [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨fun h => ⟨⟨Nat.pos_of_dvd_of_pos h.1 hn0,
      (Nat.le_of_dvd hn0 h.1).trans hi⟩,h.1⟩, fun h => ⟨h.2, hn0.ne'⟩⟩
  rw [Finset.sum_congr rfl inner, Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ => ?_
  have multiples : (Finset.Icc 1 N).filter (fun n => d ∣ n) =
      (Finset.range N.succ).filter (fun n => n ≠ 0 ∧ d ∣ n) := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]
    omega
  rw [← Finset.sum_filter, Finset.sum_const, multiples, Nat.card_multiples',
    nsmul_eq_mul, mul_comm]

theorem err28 (P : Set ℕ) (N d : ℕ) (hd : 0 < d) :
    |(if okP Pᶜ d then (1 : ℝ) else 0) +
      valP P d * ((N : ℝ) / d - ((N / d : ℕ) : ℝ))| ≤ 1 := by
  by_cases h : okP Pᶜ d
  · rw [ite_eq_left h]
    by_cases h1 : d = 1
    · simp [h1]
    · obtain ⟨p,hp,hpd⟩ := Nat.exists_prime_and_dvd h1
      have hn : ¬okP P d := fun h' => (h p hp hpd) (h' p hp hpd)
      simp [valP, hn]
  rw [ite_eq_right h, zero_add, abs_mul]
  have hμ : |valP P d| ≤ 1 := by
    unfold valP
    split
    · exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := d))
    · simp
  have hpos : (0 : ℝ) < d := by exact_mod_cast hd
  have hm : ((N % d : ℕ) : ℝ) + d * ((N / d : ℕ) : ℝ) = N := by
    exact_mod_cast Nat.mod_add_div N d
  have he : (N : ℝ) / d - ((N / d : ℕ) : ℝ) = ((N % d : ℕ) : ℝ) / d := by
    rw [sub_eq_iff_eq_add, div_eq_iff hpos.ne', add_mul, div_mul_cancel₀ _ hpos.ne', mul_comm _ (d : ℝ)]
    exact hm.symm
  rw [he, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) hpos.le)]
  have hu : ((N % d : ℕ) : ℝ) / d ≤ 1 :=
    (div_le_one hpos).mpr (by exact_mod_cast (Nat.mod_lt N hd).le)
  exact (mul_le_of_le_one_right (abs_nonneg _) hu).trans hμ

noncomputable def partial28 (P : Set ℕ) (N : ℕ) : ℝ :=
  ∑ d ∈ Finset.Icc 1 N, valP P d / (d : ℝ)

def claim_1 : Prop := ∀ (P : Set ℕ) (N : ℕ), |partial28 P N| ≤ 1

theorem prove_claim_1 : claim_1 := by
  intro P N
  by_cases nz : N = 0
  · simp [nz, partial28]
  have pos : 0 < (N : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero nz
  have h : (∑ d ∈ Finset.Icc 1 N, if okP Pᶜ d then (1 : ℝ) else 0) =
      ∑ d ∈ Finset.Icc 1 N, valP P d * ((N / d : ℕ) : ℝ) := by
    rw [← swap28]
    exact Finset.sum_congr rfl fun n hn => (cancel28 P n (mem_Icc.mp hn).1).symm
  let term := fun d : ℕ => (if okP Pᶜ d then (1 : ℝ) else 0) +
    valP P d * ((N : ℝ) / d - ((N / d : ℕ) : ℝ))
  have e : (N : ℝ) * partial28 P N = ∑ d ∈ Finset.Icc 1 N, term d := by
    unfold term partial28
    rw [sum_add_distrib, h, ← sum_add_distrib, mul_sum]
    apply sum_congr rfl
    intro d _
    ring
  apply le_of_mul_le_mul_left _ pos
  rw [mul_one, ← abs_of_pos pos, ← abs_mul, e, abs_of_pos pos]
  calc
    _ ≤ ∑ d ∈ Finset.Icc 1 N, |term d| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _d ∈ Finset.Icc 1 N, (1 : ℝ) :=
      sum_le_sum fun d hd => err28 P N d (mem_Icc.mp hd).1
    _ = _ := by simp

-- Limits taken by increasing cutoff, including Euler products with limit zero.
def toLimit28 (u : ℕ → ℝ) (L : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ M : ℕ, ∀ n : ℕ, M ≤ n → |u n - L| < ε

noncomputable def primes28 (P : Set ℕ) (n : ℕ) : Finset ℕ :=
  (Finset.Icc 1 n).filter (fun p => Nat.Prime p ∧ p ∈ P)

noncomputable def euler28 (P : Set ℕ) (n : ℕ) : ℝ :=
  ∏ p ∈ primes28 P n, (1 - 1 / (p : ℝ))

def diverges28 (P : Set ℕ) : Prop :=
  ∀ B : ℝ, ∃ n : ℕ, B < ∑ p ∈ primes28 P n, (1 : ℝ) / p

def claim_2 : Prop :=
  ∀ P : Set ℕ, (∃ L : ℝ, toLimit28 (euler28 P) L ∧ toLimit28 (partial28 P) L) ∧
    (toLimit28 (partial28 P) 0 ↔ diverges28 P)

end Audit.A8798
