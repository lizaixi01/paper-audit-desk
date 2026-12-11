import Mathlib
import Audit.A1636

set_option autoImplicit false

namespace Sub.S2021

theorem solution : Audit.A1636.claim_8 := by
  have hpow : ∀ (p k : ℕ), 2 ≤ p → 2 ≤ k → p + k ≤ p ^ k := by
    intro p k hp hk
    induction k, hk using Nat.le_induction with
    | base =>
      have h : p * 2 ≤ p * p := Nat.mul_le_mul_left p hp
      rw [pow_two]
      omega
    | succ k hk ih =>
      rw [pow_succ]
      have hge : p ^ k * 2 ≤ p ^ k * p := Nat.mul_le_mul_left _ hp
      have hpos : 0 < p ^ k := pow_pos (by omega) k
      omega
  have hsumprod : ∀ (s : Finset ℕ) (f : ℕ → ℕ), s.Nonempty →
      (∀ p ∈ s, 2 ≤ f p) → ∑ p ∈ s, f p ≤ ∏ p ∈ s, f p := by
    intro s f
    induction s using Finset.induction with
    | empty =>
      intro hne _
      simp at hne
    | insert a s has ih =>
      intro _ hf
      have hf' : ∀ p ∈ s, 2 ≤ f p := fun p hp => hf p (Finset.mem_insert_of_mem hp)
      have hfa : 2 ≤ f a := hf a (Finset.mem_insert_self a s)
      rw [Finset.sum_insert has, Finset.prod_insert has]
      rcases Finset.eq_empty_or_nonempty s with rfl | hne
      · simp
      · have ih' := ih hne hf'
        obtain ⟨b, hb⟩ := hne
        have hprodge : f b ≤ ∏ p ∈ s, f p :=
          Finset.single_le_prod (fun p hp => by have h := hf' p hp; omega) hb
        have hP : 2 ≤ ∏ p ∈ s, f p := le_trans (hf' b hb) hprodge
        have hkey : f a + ∏ p ∈ s, f p ≤ f a * ∏ p ∈ s, f p := by
          have step1 : (2 : ℕ) * (∏ p ∈ s, f p - 1) ≤ f a * (∏ p ∈ s, f p - 1) :=
            Nat.mul_le_mul hfa le_rfl
          have step2 : ∏ p ∈ s, f p ≤ 2 * (∏ p ∈ s, f p - 1) := by omega
          have step3 : f a * ∏ p ∈ s, f p = f a * (∏ p ∈ s, f p - 1) + f a := by
            conv_lhs => rw [show ∏ p ∈ s, f p = (∏ p ∈ s, f p - 1) + 1 by omega]
            rw [mul_add, mul_one]
          omega
        omega
  intro n hn
  have hn0 : n ≠ 0 := by omega
  have hfirst : Audit.A1636.vFun n ≤ n := by
    rcases eq_or_ne n 1 with rfl | hn1
    · simp [Audit.A1636.vFun]
    · have hsupp_ne : n.factorization.support.Nonempty := by
        obtain ⟨p, hp_prime, hp_dvd⟩ := Nat.exists_prime_and_dvd hn1
        refine ⟨p, ?_⟩
        rw [Nat.support_factorization]
        exact Nat.mem_primeFactors.mpr ⟨hp_prime, hp_dvd, hn0⟩
      have hprime : ∀ p ∈ n.factorization.support, p.Prime := by
        intro p hp
        rw [Nat.support_factorization] at hp
        exact Nat.prime_of_mem_primeFactors hp
      have hterm : ∀ p ∈ n.factorization.support,
          (p + if 1 < n.factorization p then n.factorization p else 0) ≤
            p ^ n.factorization p := by
        intro p hp
        have hp_prime := hprime p hp
        have hp2 : 2 ≤ p := hp_prime.two_le
        have hα : n.factorization p ≠ 0 := Finsupp.mem_support_iff.mp hp
        by_cases h1 : n.factorization p = 1
        · simp [h1]
        · have hgt : 1 < n.factorization p := by omega
          rw [if_pos hgt]
          exact hpow p _ hp2 hgt
      have hge2 : ∀ p ∈ n.factorization.support, 2 ≤ p ^ n.factorization p := by
        intro p hp
        have hp_prime := hprime p hp
        have hp2 : 2 ≤ p := hp_prime.two_le
        have hα : n.factorization p ≠ 0 := Finsupp.mem_support_iff.mp hp
        have hα1 : 1 ≤ n.factorization p := Nat.pos_of_ne_zero hα
        calc (2 : ℕ) ≤ p := hp2
          _ = p ^ 1 := (pow_one p).symm
          _ ≤ p ^ n.factorization p := pow_le_pow_right₀ (by omega) hα1
      have hsum_le : (∑ p ∈ n.factorization.support,
            (p + if 1 < n.factorization p then n.factorization p else 0)) ≤
          ∑ p ∈ n.factorization.support, p ^ n.factorization p :=
        Finset.sum_le_sum hterm
      have hprod_eq : ∏ p ∈ n.factorization.support, p ^ n.factorization p = n := by
        have h := Nat.prod_factorization_pow_eq_self hn0
        rwa [Finsupp.prod] at h
      unfold Audit.A1636.vFun
      calc (∑ p ∈ n.factorization.support,
              (p + if 1 < n.factorization p then n.factorization p else 0))
          ≤ ∑ p ∈ n.factorization.support, p ^ n.factorization p := hsum_le
        _ ≤ ∏ p ∈ n.factorization.support, p ^ n.factorization p :=
          hsumprod _ _ hsupp_ne hge2
        _ = n := hprod_eq
  refine ⟨hfirst, ?_⟩
  unfold Audit.A1636.decLen
  exact Nat.le_length_digits_le 10 _ _ hfirst

end Sub.S2021
