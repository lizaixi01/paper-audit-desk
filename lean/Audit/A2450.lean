import Mathlib

set_option autoImplicit false

namespace Audit.A2450

/-- Auxiliary definition: number of decimal digits, with value 0 at 0. -/
def decLen (n : ℕ) : ℕ := (Nat.digits 10 n).length

/-- Auxiliary definition: reverse the base b digits of n. -/
def revB (b n : ℕ) : ℕ := Nat.ofDigits b (Nat.digits b n).reverse

/-- Auxiliary definition: the additive function v, summed over prime factors. -/
def vFun (n : ℕ) : ℕ :=
  ∑ p ∈ n.factorization.support,
    (p + if 1 < n.factorization p then n.factorization p else 0)

/-- Auxiliary predicate: v-palindrome in base b in the sense of Definition 1.4. -/
def isVP (b n : ℕ) : Prop :=
  2 ≤ b ∧ 1 ≤ n ∧ ¬ b ∣ n ∧ n ≠ revB b n ∧ vFun n = vFun (revB b n)

/-- Theorem 1.1: prime v-palindromes in base 10. -/
def claim_1 : Prop :=
  ∀ p : ℕ, (Nat.Prime p ∧ isVP 10 p) ↔
    (Nat.Prime p ∧ ∃ m : ℕ, 4 ≤ m ∧ p = 5 * 10 ^ m - 1 ∧ Nat.Prime (5 * 10 ^ m - 3))

/-- Lemma 2.1: monotonicity of decimal length. -/
def claim_2 : Prop :=
  ∀ m n : ℕ, m ≤ n → decLen m ≤ decLen n

/-- Lemma 2.2: characterization of decimal length. -/
def claim_3 : Prop :=
  ∀ (n ℓ : ℕ), 1 ≤ n → 1 ≤ ℓ →
    (decLen n = ℓ ↔ 10 ^ (ℓ - 1) ≤ n ∧ n < 10 ^ ℓ)

/-- Lemma 2.3: decimal length of a product, with the Iverson bracket term. -/
def claim_4 : Prop :=
  ∀ m n : ℕ, 1 ≤ m → 1 ≤ n →
    decLen (m * n) =
      decLen m + decLen n -
        (if m * n < 10 ^ (decLen m + decLen n - 1) then 1 else 0) ∧
    decLen m + decLen n - 1 ≤ decLen (m * n) ∧
    decLen (m * n) ≤ decLen m + decLen n

/-- Lemma 2.4: decimal length of a finite product. -/
def claim_5 : Prop :=
  ∀ (ι : Type*) (s : Finset ι) (n : ι → ℕ), 1 ≤ s.card →
    (∀ i ∈ s, 1 ≤ n i) →
    (∑ i ∈ s, decLen (n i)) - (s.card - 1) ≤ decLen (∏ i ∈ s, n i)

/-- Lemma 2.5: sum at most product for real numbers at least 2. -/
def claim_6 : Prop :=
  ∀ (ι : Type*) (s : Finset ι) (x : ι → ℝ), (∀ i ∈ s, 2 ≤ x i) →
    (∑ i ∈ s, x i) ≤ ∏ i ∈ s, x i

/-- Lemma 2.6: values of v at prime powers. -/
def claim_7 : Prop :=
  ∀ (p α : ℕ), Nat.Prime p →
    ((α = 0 ∨ α = 1) → vFun (p ^ α) ≤ p ^ α ∧ p ^ α ≤ p + α) ∧
    (1 < α → vFun (p ^ α) = p + α ∧ p + α ≤ p ^ α)

/-- Lemma 2.7: v is at most the identity and does not increase length. -/
def claim_8 : Prop :=
  ∀ n : ℕ, 1 ≤ n → vFun n ≤ n ∧ decLen (vFun n) ≤ decLen n

/-- Lemma 2.8(a): a logarithmic bound. -/
def claim_9 : Prop :=
  ∀ x : ℝ, -1 < x →
    Real.logb 2 ((10 : ℝ) ^ (x + 1) - 1) < (x + 1) * Real.logb 2 10

/-- Lemma 2.8(b): a power bound for the logarithm of 10. -/
def claim_10 : Prop :=
  ∀ n : ℕ, 2 ≤ n →
    ((n : ℝ) + 1) * Real.logb 2 10 < (10 : ℝ) ^ ((n : ℝ) - 1)

/-- Lemma 3.1 under the paper's standing setup (restated inside the claim):
p is a prime v-palindrome in base 10 with m+1 decimal digits, m >= 4, r(p) > p,
r(p) is composite, r(p) = f * q^beta with q the largest prime factor of r(p) and
q^beta the highest power of q dividing r(p). Part (i) is the double equality
v(f) = p - v(q^beta) = p - q - iota(beta) with iota(beta) = beta if beta > 1 else 0,
part (ii) applies L to it, part (iii) is the lower bound with p - q - beta. -/
def claim_11 : Prop :=
  ∀ (p m f q β : ℕ), Nat.Prime p → isVP 10 p → decLen p = m + 1 → 4 ≤ m →
    p < revB 10 p → ¬ Nat.Prime (revB 10 p) → revB 10 p = f * q ^ β →
    Nat.Prime q → 1 ≤ β → q ^ β ∣ revB 10 p → ¬ (q ^ (β + 1) ∣ revB 10 p) →
    (∀ s : ℕ, Nat.Prime s → s ∣ revB 10 p → s ≤ q) →
    vFun f = p - vFun (q ^ β) ∧
    vFun f = p - q - (if 1 < β then β else 0) ∧
    decLen (vFun f) = decLen (p - q - (if 1 < β then β else 0)) ∧
    decLen (vFun f) ≥ decLen (p - q - β)

/-- Lemma 3.2 under the paper's standing setup: beta <= log_2(10^(m+1) - 1)
and log_2(10^(m+1) - 1) < 10^(m-1), with beta read as a real number and L(q) = ell. -/
def claim_12 : Prop :=
  ∀ (p m f q β : ℕ), Nat.Prime p → isVP 10 p → decLen p = m + 1 → 4 ≤ m →
    p < revB 10 p → ¬ Nat.Prime (revB 10 p) → revB 10 p = f * q ^ β →
    Nat.Prime q → 1 ≤ β → q ^ β ∣ revB 10 p → ¬ (q ^ (β + 1) ∣ revB 10 p) →
    (∀ s : ℕ, Nat.Prime s → s ∣ revB 10 p → s ≤ q) →
    (β : ℝ) ≤ Real.logb 2 ((10 : ℝ) ^ (m + 1) - 1) ∧
    Real.logb 2 ((10 : ℝ) ^ (m + 1) - 1) < (10 : ℝ) ^ (m - 1)

/-- Lemma 3.3 under the paper's standing setup, with ell = L(q) and the
case ell <= m - 1: then L(p - q - beta) >= m, L(p - q - iota(beta)) >= m and L(v(f)) >= m. -/
def claim_13 : Prop :=
  ∀ (p m f q β ℓ : ℕ), Nat.Prime p → isVP 10 p → decLen p = m + 1 → 4 ≤ m →
    p < revB 10 p → ¬ Nat.Prime (revB 10 p) → revB 10 p = f * q ^ β →
    Nat.Prime q → 1 ≤ β → q ^ β ∣ revB 10 p → ¬ (q ^ (β + 1) ∣ revB 10 p) →
    (∀ s : ℕ, Nat.Prime s → s ∣ revB 10 p → s ≤ q) →
    decLen q = ℓ → ℓ ≤ m - 1 →
    decLen (p - q - β) ≥ m ∧
    decLen (p - q - (if 1 < β then β else 0)) ≥ m ∧
    decLen (vFun f) ≥ m

/-- Lemma 3.4 under the paper's standing setup, with ell = L(q): the two
equalities with the Iverson bracket on r(p), and the bounds (iii) L(q^beta) >= ell,
(iv) L(f) <= m+1, (v) L(f) <= m+2-ell, (vi) L(f) <= m+1-beta*(ell-1),
(vii) L(p - q - beta) <= m+2-ell. -/
def claim_14 : Prop :=
  ∀ (p m f q β ℓ : ℕ), Nat.Prime p → isVP 10 p → decLen p = m + 1 → 4 ≤ m →
    p < revB 10 p → ¬ Nat.Prime (revB 10 p) → revB 10 p = f * q ^ β →
    Nat.Prime q → 1 ≤ β → q ^ β ∣ revB 10 p → ¬ (q ^ (β + 1) ∣ revB 10 p) →
    (∀ s : ℕ, Nat.Prime s → s ∣ revB 10 p → s ≤ q) →
    decLen q = ℓ →
    decLen f = m + 1 - decLen (q ^ β) +
      (if revB 10 p < 10 ^ (decLen f + decLen (q ^ β) - 1) then 1 else 0) ∧
    decLen (q ^ β) = m + 1 - decLen f +
      (if revB 10 p < 10 ^ (decLen f + decLen (q ^ β) - 1) then 1 else 0) ∧
    decLen (q ^ β) ≥ ℓ ∧
    decLen f ≤ m + 1 ∧
    decLen f ≤ m + 2 - ℓ ∧
    decLen f ≤ m + 1 - β * (ℓ - 1) ∧
    decLen (p - q - β) ≤ m + 2 - ℓ

theorem prove_claim_2 : claim_2 := by
  intro m n hmn
  exact Nat.le_length_digits_le 10 m n hmn

theorem prove_claim_4 : claim_4 := by
  have hlen : ∀ n : ℕ, 1 ≤ n → decLen n = Nat.log 10 n + 1 := by
    intro n hn
    unfold decLen
    exact Nat.length_digits 10 n (by norm_num) (by omega)
  have hbound : ∀ n : ℕ, 1 ≤ n →
      10 ^ (decLen n - 1) ≤ n ∧ n < 10 ^ (decLen n) := by
    intro n hn
    rw [hlen n hn]
    constructor
    · have h := Nat.pow_log_le_self 10 (show n ≠ 0 by omega)
      simpa using h
    · have h := Nat.lt_pow_succ_log_self (show (1 : ℕ) < 10 by norm_num) n
      rw [Nat.succ_eq_add_one] at h
      exact h
  have hdecpos : ∀ n : ℕ, 1 ≤ n → 1 ≤ decLen n := by
    intro n hn
    rw [hlen n hn]
    omega
  have hchar : ∀ (x L : ℕ), 1 ≤ x → 1 ≤ L → 10 ^ (L - 1) ≤ x → x < 10 ^ L →
      decLen x = L := by
    intro x L hx _hL h1 h2
    obtain ⟨hd1, hd2⟩ := hbound x hx
    apply le_antisymm
    · by_contra h
      push_neg at h
      have hle : (10 : ℕ) ^ L ≤ 10 ^ (decLen x - 1) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      omega
    · by_contra h
      push_neg at h
      have hle : (10 : ℕ) ^ decLen x ≤ 10 ^ (L - 1) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      omega
  intro m n hm hn
  obtain ⟨hm1, hm2⟩ := hbound m hm
  obtain ⟨hn1, hn2⟩ := hbound n hn
  have ha : 1 ≤ decLen m := hdecpos m hm
  have hb : 1 ≤ decLen n := hdecpos n hn
  have hmn1 : 1 ≤ m * n := Nat.mul_pos hm hn
  have hprod_low : 10 ^ (decLen m + decLen n - 2) ≤ m * n := by
    have h := Nat.mul_le_mul hm1 hn1
    rw [← pow_add] at h
    have hexp : (decLen m - 1) + (decLen n - 1) =
        decLen m + decLen n - 2 := by omega
    rwa [hexp] at h
  have hprod_high : m * n < 10 ^ (decLen m + decLen n) := by
    rw [pow_add]
    exact mul_lt_mul'' hm2 hn2 (by omega) (by positivity)
  have heq : decLen (m * n) =
      decLen m + decLen n -
        (if m * n < 10 ^ (decLen m + decLen n - 1) then 1 else 0) := by
    by_cases hlt : m * n < 10 ^ (decLen m + decLen n - 1)
    · rw [if_pos hlt]
      have hlow : 10 ^ ((decLen m + decLen n - 1) - 1) ≤ m * n := by
        have hexp : (decLen m + decLen n - 1) - 1 =
            decLen m + decLen n - 2 := by omega
        rw [hexp]
        exact hprod_low
      exact hchar (m * n) (decLen m + decLen n - 1)
        hmn1 (by omega) hlow hlt
    · rw [if_neg hlt]
      have hge : 10 ^ (decLen m + decLen n - 1) ≤ m * n :=
        le_of_not_gt hlt
      have h := hchar (m * n) (decLen m + decLen n)
        hmn1 (by omega) hge hprod_high
      simpa using h
  refine ⟨heq, ?_, ?_⟩
  · rw [heq]
    split_ifs <;> omega
  · rw [heq]
    split_ifs <;> omega

theorem prove_claim_5 : claim_5 := by
  have hlen : ∀ n : ℕ, 1 ≤ n → decLen n = Nat.log 10 n + 1 := by
    intro n hn
    unfold decLen
    exact Nat.length_digits 10 n (by norm_num) (by omega)
  have hbound : ∀ n : ℕ, 1 ≤ n →
      10 ^ (decLen n - 1) ≤ n ∧ n < 10 ^ (decLen n) := by
    intro n hn
    rw [hlen n hn]
    constructor
    · have h := Nat.pow_log_le_self 10 (show n ≠ 0 by omega)
      simpa using h
    · have h := Nat.lt_pow_succ_log_self (show (1 : ℕ) < 10 by norm_num) n
      rw [Nat.succ_eq_add_one] at h
      exact h
  have hdecpos : ∀ n : ℕ, 1 ≤ n → 1 ≤ decLen n := by
    intro n hn
    rw [hlen n hn]
    omega
  have hmul : ∀ m n : ℕ, 1 ≤ m → 1 ≤ n →
      decLen m + decLen n - 1 ≤ decLen (m * n) := by
    intro m n hm hn
    obtain ⟨hm1, _hm2⟩ := hbound m hm
    obtain ⟨hn1, _hn2⟩ := hbound n hn
    obtain ⟨_hL1, hL2⟩ := hbound (m * n) (Nat.mul_pos hm hn)
    have ha := hdecpos m hm
    have hb := hdecpos n hn
    have hprod_low : 10 ^ (decLen m + decLen n - 2) ≤ m * n := by
      have h := Nat.mul_le_mul hm1 hn1
      rw [← pow_add] at h
      have hexp : (decLen m - 1) + (decLen n - 1) =
          decLen m + decLen n - 2 := by omega
      rwa [hexp] at h
    by_contra hlt
    have hle : decLen (m * n) ≤
        decLen m + decLen n - 2 := by omega
    have hpowle : (10 : ℕ) ^ decLen (m * n) ≤
        10 ^ (decLen m + decLen n - 2) :=
      pow_le_pow_right₀ (by norm_num) hle
    have hlt2 : m * n < 10 ^ (decLen m + decLen n - 2) :=
      lt_of_lt_of_le hL2 hpowle
    omega
  intro ι s n _hs hn
  have haux : ∀ t : Finset ι, (∀ i ∈ t, 1 ≤ n i) →
      (∑ i ∈ t, decLen (n i)) - (t.card - 1) ≤
        decLen (∏ i ∈ t, n i) := by
    intro t
    classical
    induction t using Finset.induction with
    | empty =>
        intro _
        simp
    | insert a t ha ih =>
        intro ht
        have ht' : ∀ i ∈ t, 1 ≤ n i := fun i hi => ht i (Finset.mem_insert_of_mem hi)
        have ha1 : 1 ≤ n a := ht a (Finset.mem_insert_self a t)
        have ih' := ih ht'
        have hprod1 : 1 ≤ ∏ i ∈ t, n i := Finset.prod_pos (f := n) (s := t) (fun i hi => ht' i hi)
        have hlow := hmul (n a) (∏ i ∈ t, n i) ha1 hprod1
        rcases Finset.eq_empty_or_nonempty t with rfl | hne
        · simp
        · have hC : 1 ≤ t.card := Finset.card_pos.mpr hne
          rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha, Finset.prod_insert ha]
          omega
  exact haux s hn

theorem prove_claim_7 : claim_7 := by
  intro p α hp
  have hp2 : 2 ≤ p := hp.two_le
  have hfac : (p ^ α).factorization = Finsupp.single p α := hp.factorization_pow
  have hv0 : α = 0 → vFun (p ^ α) = 0 := by
    intro h
    subst h
    simp [vFun]
  have hv1 : α = 1 → vFun (p ^ α) = p := by
    intro h
    subst h
    unfold vFun
    rw [hfac, Finsupp.support_single p (by norm_num : (1 : ℕ) ≠ 0)]
    simp
  have hvgt : 1 < α → vFun (p ^ α) = p + α := by
    intro hgt
    have hne : α ≠ 0 := by omega
    unfold vFun
    rw [hfac, Finsupp.support_single p hne]
    simp [hgt]
  have hpow : ∀ k : ℕ, 2 ≤ k → p + k ≤ p ^ k := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base =>
      have h : p * 2 ≤ p * p := Nat.mul_le_mul_left p hp2
      rw [pow_two]
      omega
    | succ k hk ih =>
      rw [pow_succ]
      have hge : p ^ k * 2 ≤ p ^ k * p := Nat.mul_le_mul_left _ hp2
      have hpos : 0 < p ^ k := pow_pos (by omega) k
      omega
  constructor
  · intro hα
    rcases hα with rfl | rfl
    · refine ⟨?_, ?_⟩
      · rw [hv0 rfl]
        simp
      · simp only [pow_zero, add_zero]
        omega
    · refine ⟨?_, ?_⟩
      · rw [hv1 rfl]
        simp
      · simp only [pow_one]
        omega
  · intro hgt
    exact ⟨hvgt hgt, hpow α (by omega)⟩

theorem prove_claim_8 : claim_8 := by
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
  have hfirst : vFun n ≤ n := by
    rcases eq_or_ne n 1 with rfl | hn1
    · simp [vFun]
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
      unfold vFun
      calc (∑ p ∈ n.factorization.support,
              (p + if 1 < n.factorization p then n.factorization p else 0))
          ≤ ∑ p ∈ n.factorization.support, p ^ n.factorization p := hsum_le
        _ ≤ ∏ p ∈ n.factorization.support, p ^ n.factorization p :=
          hsumprod _ _ hsupp_ne hge2
        _ = n := hprod_eq
  refine ⟨hfirst, ?_⟩
  unfold decLen
  exact Nat.le_length_digits_le 10 _ _ hfirst

theorem prove_claim_9 : claim_9 := by
  intro x hx
  have hx1 : 0 < x + 1 := by linarith
  have h10 : (1 : ℝ) < (10 : ℝ) ^ (x + 1) := Real.one_lt_rpow (by norm_num) hx1
  have hpos : 0 < (10 : ℝ) ^ (x + 1) - 1 := by linarith
  have hlt : (10 : ℝ) ^ (x + 1) - 1 < (10 : ℝ) ^ (x + 1) := by linarith
  have step1 : Real.logb 2 ((10 : ℝ) ^ (x + 1) - 1) < Real.logb 2 ((10 : ℝ) ^ (x + 1)) :=
    Real.logb_lt_logb (by norm_num) hpos hlt
  have step2 : Real.logb 2 ((10 : ℝ) ^ (x + 1)) = (x + 1) * Real.logb 2 10 :=
    Real.logb_rpow_eq_mul_logb_of_pos (by norm_num)
  rw [step2] at step1
  exact step1

theorem prove_claim_10 : claim_10 := by
  have h10lt : (10 : ℝ) < (2 : ℝ) ^ ((10 : ℝ) / 3) := by
    have hcube : ((2 : ℝ) ^ ((10 : ℝ) / 3)) ^ 3 = 1024 := by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ ((10 : ℝ) / 3)) 3,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      have hexp : (10 : ℝ) / 3 * ((3 : ℕ) : ℝ) = ((10 : ℕ) : ℝ) := by norm_num
      rw [hexp, Real.rpow_natCast]
      norm_num
    have hypos : 0 ≤ (2 : ℝ) ^ ((10 : ℝ) / 3) := Real.rpow_nonneg (by norm_num) _
    by_contra hle
    push_neg at hle
    have hle3 : ((2 : ℝ) ^ ((10 : ℝ) / 3)) ^ 3 ≤ (10 : ℝ) ^ 3 :=
      pow_le_pow_left₀ hypos hle 3
    rw [hcube] at hle3
    norm_num at hle3
  have hlog : Real.logb 2 10 < 10 / 3 := by
    rw [Real.logb_lt_iff_lt_rpow (by norm_num) (by norm_num)]
    exact h10lt
  have hnat : ∀ n : ℕ, 2 ≤ n → 10 * (n + 1) ≤ 3 * 10 ^ (n - 1) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => norm_num
    | succ n hn ih =>
      have h1 : n + 1 - 1 = n := by omega
      rw [h1]
      have hpowstep : (10 : ℕ) ^ n = 10 ^ (n - 1) * 10 := by
        conv_lhs => rw [show n = (n - 1) + 1 by omega]
        rw [pow_succ]
      rw [hpowstep]
      have hge1 : 1 ≤ 10 ^ (n - 1) := Nat.one_le_pow _ _ (by norm_num)
      omega
  intro n hn
  have hcast : (10 : ℝ) * ((n : ℝ) + 1) ≤ 3 * (10 : ℝ) ^ (n - 1) := by
    have h := hnat n hn
    have h' : ((10 * (n + 1) : ℕ) : ℝ) ≤ ((3 * 10 ^ (n - 1) : ℕ) : ℝ) := by
      exact_mod_cast h
    push_cast at h'
    exact h'
  have hexp : ((n : ℝ) - 1) = (((n - 1 : ℕ)) : ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  calc ((n : ℝ) + 1) * Real.logb 2 10
      < ((n : ℝ) + 1) * (10 / 3) := by
        apply mul_lt_mul_of_pos_left hlog
        positivity
    _ ≤ (10 : ℝ) ^ ((n : ℝ) - 1) := by
        rw [hexp, Real.rpow_natCast]
        linarith [hcast]

theorem prove_claim_3 : claim_3 := by
  have hlen : ∀ n : ℕ, 1 ≤ n → decLen n = Nat.log 10 n + 1 := by
    intro n hn
    unfold decLen
    exact Nat.length_digits 10 n (by norm_num) (by omega)
  have hbound : ∀ n : ℕ, 1 ≤ n → 10 ^ (decLen n - 1) ≤ n ∧ n < 10 ^ (decLen n) := by
    intro n hn
    rw [hlen n hn]
    constructor
    · have h := Nat.pow_log_le_self 10 (show n ≠ 0 by omega)
      simpa using h
    · have h := Nat.lt_pow_succ_log_self (show (1 : ℕ) < 10 by norm_num) n
      rw [Nat.succ_eq_add_one] at h
      exact h
  have hchar : ∀ (y L : ℕ), 1 ≤ y → 1 ≤ L → 10 ^ (L - 1) ≤ y → y < 10 ^ L → decLen y = L := by
    intro y L hy _hL h1 h2
    obtain ⟨hd1, hd2⟩ := hbound y hy
    apply le_antisymm
    · by_contra h
      push_neg at h
      have hle : (10 : ℕ) ^ L ≤ 10 ^ (decLen y - 1) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      omega
    · by_contra h
      push_neg at h
      have hle : (10 : ℕ) ^ decLen y ≤ 10 ^ (L - 1) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      omega
  intro n ℓ hn hℓ
  constructor
  · intro h
    rw [← h]
    exact hbound n hn
  · intro h
    exact hchar n ℓ hn hℓ h.1 h.2

theorem prove_claim_6 : claim_6 := by
  intro ι s x hx
  classical
  have main : ∀ (u : Finset ι) (y : ι → ℝ), (∀ i ∈ u, 2 ≤ y i) →
      (∑ i ∈ u, y i) ≤ ∏ i ∈ u, y i := by
    intro u y hy
    induction u using Finset.induction with
    | empty => simp
    | insert a t ha ih =>
      have hyt : ∀ i ∈ t, 2 ≤ y i := fun i hi => hy i (Finset.mem_insert_of_mem hi)
      have hya : 2 ≤ y a := hy a (Finset.mem_insert_self a t)
      rw [Finset.sum_insert ha, Finset.prod_insert ha]
      have hprod2 : ∀ (w : Finset ι), w.Nonempty → (∀ i ∈ w, 2 ≤ y i) → 2 ≤ ∏ i ∈ w, y i := by
        intro w
        induction w using Finset.induction with
        | empty =>
          intro hne
          rcases hne with ⟨c, hc⟩
          simp at hc
        | insert c u hc ihu =>
          intro _ hu
          rw [Finset.prod_insert hc]
          have hu' : ∀ i ∈ u, 2 ≤ y i := fun i hi => hu i (Finset.mem_insert_of_mem hi)
          have hc2 : 2 ≤ y c := hu c (Finset.mem_insert_self c u)
          rcases Finset.eq_empty_or_nonempty u with h0 | hne
          · subst h0
            simp
            linarith
          · have ih2 := ihu hne hu'
            nlinarith
      rcases Finset.eq_empty_or_nonempty t with h0 | hne
      · subst h0
        simp
      · have hP := hprod2 t hne hyt
        have ih' := ih hyt
        nlinarith
  exact main s x hx

theorem vFun_mul_coprime (a b : ℕ) (hab : Nat.Coprime a b) :
    vFun (a * b) = vFun a + vFun b := by
  classical
  rcases eq_or_ne a 0 with rfl | ha0
  · rw [Nat.coprime_zero_left] at hab
    subst hab
    simp [vFun]
  rcases eq_or_ne b 0 with rfl | hb0
  · rw [Nat.coprime_zero_right] at hab
    subst hab
    simp [vFun]
  have hazero : ∀ p ∈ b.factorization.support, a.factorization p = 0 := by
    intro p hp
    have hmem : p ∈ b.primeFactors := by rw [← Nat.support_factorization]; exact hp
    obtain ⟨hpp, hpdb, -⟩ := Nat.mem_primeFactors.mp hmem
    have hnd : ¬ p ∣ a := by
      intro hpda
      have hg : p ∣ Nat.gcd a b := Nat.dvd_gcd hpda hpdb
      rw [hab] at hg
      exact hpp.not_dvd_one hg
    exact Nat.factorization_eq_zero_of_not_dvd hnd
  have hbzero : ∀ p ∈ a.factorization.support, b.factorization p = 0 := by
    intro p hp
    have hmem : p ∈ a.primeFactors := by rw [← Nat.support_factorization]; exact hp
    obtain ⟨hpp, hpda, -⟩ := Nat.mem_primeFactors.mp hmem
    have hnd : ¬ p ∣ b := by
      intro hpdb
      have hg : p ∣ Nat.gcd a b := Nat.dvd_gcd hpda hpdb
      rw [hab] at hg
      exact hpp.not_dvd_one hg
    exact Nat.factorization_eq_zero_of_not_dvd hnd
  have hdisj : Disjoint a.factorization.support b.factorization.support := by
    rw [Finset.disjoint_left]
    intro p hpa hpb
    have h0 := hbzero p hpa
    have hne := Finsupp.mem_support_iff.mp hpb
    exact hne h0
  have hmul := Nat.factorization_mul_of_coprime hab
  unfold vFun
  rw [hmul, Finsupp.support_add_eq hdisj, Finset.sum_union hdisj]
  congr 1
  · exact Finset.sum_congr rfl (fun p hp => by rw [Finsupp.add_apply, hbzero p hp, Nat.add_zero])
  · exact Finset.sum_congr rfl (fun p hp => by rw [Finsupp.add_apply, hazero p hp, Nat.zero_add])

theorem prove_claim_11 : claim_11 := by
  intro p m f q β hp hvp hlen h4 hlt hcomp hfac hq hb1 hdvd hmax hall
  obtain ⟨-, -, -, -, hvv⟩ := hvp
  have hpv : vFun p = p := by
    unfold vFun
    rw [hp.factorization, Finsupp.support_single p (by norm_num : (1 : ℕ) ≠ 0)]
    simp
  have hqv : vFun (q ^ β) = q + (if 1 < β then β else 0) := by
    unfold vFun
    rw [hq.factorization_pow, Finsupp.support_single q (by omega : β ≠ 0)]
    simp
  have hqndvd : ¬ q ∣ f := by
    intro hd
    obtain ⟨f', hf'⟩ := hd
    apply hmax
    refine ⟨f', ?_⟩
    rw [hfac, hf', pow_succ]
    ring
  have hcopq : Nat.Coprime f q := (hq.coprime_iff_not_dvd.mpr hqndvd).symm
  have hcop : Nat.Coprime f (q ^ β) := hcopq.pow_right β
  have hmul : vFun (f * q ^ β) = vFun f + vFun (q ^ β) := vFun_mul_coprime f (q ^ β) hcop
  have hsum : vFun f + vFun (q ^ β) = p := by
    rw [← hmul, ← hfac, ← hvv, hpv]
  have h1 : vFun f = p - vFun (q ^ β) := by omega
  have h2 : vFun f = p - q - (if 1 < β then β else 0) := by
    rw [h1, hqv, Nat.sub_sub]
  refine ⟨h1, h2, ?_, ?_⟩
  · rw [h2]
  · have hle : p - q - β ≤ vFun f := by
      by_cases hb : 1 < β
      · rw [h2, if_pos hb]
      · have hb1' : β = 1 := by omega
        rw [h2, if_neg hb, hb1']
        omega
    exact Nat.le_length_digits_le 10 (p - q - β) (vFun f) hle

end Audit.A2450
