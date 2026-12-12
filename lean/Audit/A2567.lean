import Mathlib

set_option autoImplicit false

namespace Audit.A2567

def repCount2204 : List ℕ → ℕ → ℕ
  | [], n => if n = 0 then 1 else 0
  | a :: as, n =>
      if a = 0 then 0
      else ∑ k ∈ Finset.range (n / a + 1), repCount2204 as (n - a * k)

def nrSet (A : List ℕ) : Set ℕ :=
  {n : ℕ | 0 < n ∧ repCount2204 A n = 0}

noncomputable def frobNum (A : List ℕ) : ℤ :=
  sSup {n : ℤ | (if 0 ≤ n then repCount2204 A n.toNat else 0) = 0}

noncomputable def sylvNum (A : List ℕ) : ℕ :=
  Set.ncard (nrSet A)

noncomputable def sylvSum (A : List ℕ) : ℕ :=
  ∑' n : nrSet A, (n : ℕ)

noncomputable def sylvPowerSum (A : List ℕ) (μ : ℕ) : ℕ :=
  ∑' n : nrSet A, (n : ℕ) ^ μ

noncomputable def sylvWeightedPowerSum (A : List ℕ) (lam : ℂ) (μ : ℕ) : ℂ :=
  ∑' n : nrSet A, lam ^ (n : ℕ) * ((n : ℕ) : ℂ) ^ μ

def arithSeq (a d k : ℕ) : List ℕ :=
  (List.range k).map fun i => a + i * d

def stirling2 (n m : ℕ) : ℚ :=
  (1 / (Nat.factorial m : ℚ)) *
    ∑ i ∈ Finset.range (m + 1), (-1 : ℚ) ^ i * (Nat.choose m i : ℚ) * ((m - i : ℕ) : ℚ) ^ n

def eulerian (n m : ℕ) : ℚ :=
  ∑ k ∈ Finset.range (m + 1), (-1 : ℚ) ^ k * (Nat.choose (n + 1) k : ℚ) * ((m - k + 1 : ℕ) : ℚ) ^ n

def IsMinRes (A : List ℕ) (m : ℕ → ℕ) : Prop :=
  m 0 = 0 ∧
  ∀ i : ℕ, 1 ≤ i → i < A.head! →
    0 < m i ∧ m i % A.head! = i ∧ repCount2204 A (m i) ≠ 0 ∧
    ∀ x : ℕ, 0 < x → x % A.head! = i → repCount2204 A x ≠ 0 → m i ≤ x

/-- Lemma 1 (lem1): Expressions for g(A), n(A), s(A) via minimal residue system m_i. -/
def claim_1 : Prop :=
  ∀ (A : List ℕ) (m : ℕ → ℕ),
    A ≠ [] → (∀ a ∈ A, 0 < a) → (∀ a ∈ A, A.head! ≤ a) →
    A.foldr Nat.gcd 0 = 1 → IsMinRes A m →
    let a1 := A.head!
    frobNum A = (((Finset.Icc 1 (a1 - 1)).sup m : ℕ) : ℤ) - (a1 : ℤ) ∧
    (sylvNum A : ℚ) = (∑ i ∈ Finset.Icc 1 (a1 - 1), (m i : ℚ)) / (a1 : ℚ) - ((a1 : ℚ) - 1) / 2 ∧
    (sylvSum A : ℚ) =
      (1 / (2 * (a1 : ℚ))) * ∑ i ∈ Finset.Icc 1 (a1 - 1), (m i : ℚ) ^ 2 -
        (1 / 2 : ℚ) * ∑ i ∈ Finset.Icc 1 (a1 - 1), (m i : ℚ) + ((a1 : ℚ) ^ 2 - 1) / 12

/-- Theorem 1 (lem2): General power sum s_mu(a_1, ..., a_k) for mu >= 0. -/
def claim_2 : Prop :=
  ∀ (A : List ℕ) (m : ℕ → ℕ) (μ : ℕ),
    A ≠ [] → (∀ a ∈ A, 0 < a) → (∀ a ∈ A, A.head! ≤ a) →
    A.foldr Nat.gcd 0 = 1 → IsMinRes A m →
    let a1 := A.head!
    (sylvPowerSum A μ : ℚ) =
      (1 / ((μ : ℚ) + 1)) *
        ∑ kap ∈ Finset.range (μ + 1),
          (Nat.choose (μ + 1) kap : ℚ) * bernoulli kap * (a1 : ℚ) ^ ((kap : ℤ) - 1) *
            ∑ i ∈ Finset.Icc 1 (a1 - 1), (m i : ℚ) ^ (μ + 1 - kap) +
        (bernoulli (μ + 1) / ((μ : ℚ) + 1)) * ((a1 : ℚ) ^ (μ + 1) - 1)

/-- Theorem 2 (th:pw-arith): Power sum s_mu for arithmetic sequences. -/
def claim_3 : Prop :=
  ∀ (a d k μ : ℕ),
    0 < a → 0 < d → Nat.gcd a d = 1 → 2 ≤ k → k ≤ a →
    let q := (a - 1) / (k - 1)
    (sylvPowerSum (arithSeq a d k) μ : ℚ) =
      (1 / ((μ : ℚ) + 1)) *
        ∑ kap ∈ Finset.range (μ + 1),
          ∑ l ∈ Finset.range (μ + 1 - kap + 1),
            ∑ j ∈ Finset.range (l + 1),
              (Nat.choose (μ + 1) kap : ℚ) * (Nat.choose (μ + 1 - kap) l : ℚ) *
                (Nat.choose (l + 1) j : ℚ) *
                ((bernoulli kap * bernoulli j * (a : ℚ) ^ ((μ : ℤ) - (l : ℤ)) * (d : ℚ) ^ l) / ((l : ℚ) + 1)) *
                ((((q : ℚ) + 1) ^ (μ + 1 - kap - l) * (a : ℚ) ^ (l + 1 - j) - 1) -
                  ∑ i ∈ Finset.Icc 1 q,
                    (((i : ℚ) + 1) ^ (μ + 1 - kap - l) - (i : ℚ) ^ (μ + 1 - kap - l)) *
                      (((i * (k - 1) + 1 : ℕ) : ℚ) ^ (l + 1 - j))) +
        (bernoulli (μ + 1) / ((μ : ℚ) + 1)) * ((a : ℚ) ^ (μ + 1) - 1)

/-- Lemma 2 (lem-hh): Weighted power sum when lambda != 0, lambda != 1, and lambda^(a_1) != 1. -/
def claim_4 : Prop :=
  ∀ (A : List ℕ) (m : ℕ → ℕ) (lam : ℂ) (μ : ℕ),
    A ≠ [] → (∀ a ∈ A, 0 < a) → (∀ a ∈ A, A.head! ≤ a) →
    A.foldr Nat.gcd 0 = 1 → IsMinRes A m →
    let a1 := A.head!
    lam ≠ 0 → lam ≠ 1 → lam ^ a1 ≠ 1 → 1 ≤ μ →
    sylvWeightedPowerSum A lam μ =
      ∑ n ∈ Finset.range (μ + 1),
        (((-(a1 : ℂ)) ^ n) / (lam ^ a1 - 1) ^ (n + 1)) * (Nat.choose μ n : ℂ) *
          (∑ j ∈ Finset.range (n + 1), (eulerian n (n - j) : ℂ) * lam ^ (j * a1)) *
          (∑ i ∈ Finset.range a1, ((m i : ℂ) ^ (μ - n)) * lam ^ (m i)) +
      (((-1 : ℂ) ^ (μ + 1)) / (lam - 1) ^ (μ + 1)) *
        ∑ j ∈ Finset.range (μ + 1), (eulerian μ (μ - j) : ℂ) * lam ^ j

/-- Theorem 3 (th:wpw-arith): Weighted power sum for arithmetic progression (lambda^a != 1, lambda^d != 1). -/
def claim_5 : Prop :=
  ∀ (a d k q r μ : ℕ) (lam : ℂ),
    0 < a → 0 < d → Nat.gcd a d = 1 → 2 ≤ k → k ≤ a →
    a - 1 = q * (k - 1) + r → r < k - 1 →
    lam ≠ 0 → lam ^ a ≠ 1 → lam ^ d ≠ 1 → 1 ≤ μ →
    let ak := a + (k - 1) * d
    let f : ℂ → ℂ := fun x =>
      1 + ((x ^ d * (x ^ ak - x ^ a)) / (x ^ d - 1)) * ((x ^ (q * ak) - 1) / (x ^ ak - 1)) +
        (x ^ (q * ak + a + d) * (x ^ (r * d) - 1)) / (x ^ d - 1)
    sylvWeightedPowerSum (arithSeq a d k) lam μ =
      ∑ n ∈ Finset.range (μ + 1),
        (((-(a : ℂ)) ^ n) / (lam ^ a - 1) ^ (n + 1)) * (Nat.choose μ n : ℂ) *
          (∑ j ∈ Finset.range (n + 1), (eulerian n (n - j) : ℂ) * lam ^ (j * a)) *
          (∑ i ∈ Finset.range (μ - n + 1),
            (stirling2 (μ - n) i : ℂ) * lam ^ i *
              Filter.limUnder (nhdsWithin lam {lam}ᶜ) (iteratedDeriv i f)) +
      (((-1 : ℂ) ^ (μ + 1)) / (lam - 1) ^ (μ + 1)) *
        ∑ j ∈ Finset.range (μ + 1), (eulerian μ (μ - j) : ℂ) * lam ^ j

/-- Theorem 4 (th:wpw-arith-d1): Weighted power sum when lambda^a != 1 and lambda^d = 1 (as printed). -/
def claim_6 : Prop :=
  ∀ (a d k q r μ : ℕ) (lam : ℂ),
    0 < a → 0 < d → Nat.gcd a d = 1 → 2 ≤ k → k ≤ a →
    a - 1 = q * (k - 1) + r → r < k - 1 →
    lam ≠ 0 → lam ^ a ≠ 1 → lam ^ d = 1 → 1 ≤ μ →
    sylvWeightedPowerSum (arithSeq a d k) lam μ =
      ∑ n ∈ Finset.range (μ + 1),
        (((-(a : ℂ)) ^ n) / (lam ^ a - 1) ^ (n + 1)) * (Nat.choose μ n : ℂ) *
          (∑ j ∈ Finset.range (n + 1), (eulerian n (n - j) : ℂ) * lam ^ (j * a)) *
          (∑ ell ∈ Finset.range (μ - n + 1),
            (Nat.choose (μ - n) ell : ℂ) * ((d : ℂ) ^ ell / ((ell : ℂ) + 1)) *
              ∑ j ∈ Finset.range (ell + 1),
                (Nat.choose (ell + 1) j : ℂ) * (bernoulli j : ℂ) *
                  (-lam ^ a * (a : ℂ) ^ (μ - n - ell) -
                    ∑ s ∈ Finset.Icc 1 q,
                      (lam ^ ((s + 1) * a) * (((s + 1) * a : ℕ) : ℂ) ^ (μ - n - ell) -
                        lam ^ (s * a) * ((s * a : ℕ) : ℂ) ^ (μ - n - ell)) *
                        (((s * (k - 1) + 1 : ℕ) : ℂ) ^ (ell + 1 - j)) +
                    lam ^ ((q + 1) * a) * (((q + 1) * a : ℕ) : ℂ) ^ (μ - n - ell) *
                      (((q * (k - 1) + r + 1 : ℕ) : ℂ) ^ (ell + 1 - j)))) +
      (((-1 : ℂ) ^ (μ + 1)) / (lam - 1) ^ (μ + 1)) *
        ∑ j ∈ Finset.range (μ + 1), (eulerian μ (μ - j) : ℂ) * lam ^ j

/-- Theorem 5 (lem-hh-a1): Weighted power sum when lambda^a = 1. -/
def claim_7 : Prop :=
  ∀ (a d k : ℕ) (m : ℕ → ℕ) (lam : ℂ) (μ : ℕ),
    0 < a → 0 < d → Nat.gcd a d = 1 → 2 ≤ k → k ≤ a →
    IsMinRes (arithSeq a d k) m →
    lam ≠ 0 → lam ≠ 1 → lam ^ a = 1 → 1 ≤ μ →
    sylvWeightedPowerSum (arithSeq a d k) lam μ =
      (1 / ((μ : ℂ) + 1)) *
        ∑ n ∈ Finset.range (μ + 1),
          (Nat.choose (μ + 1) n : ℂ) * (bernoulli n : ℂ) * (a : ℂ) ^ ((n : ℤ) - 1) *
            ∑ i ∈ Finset.Icc 1 (a - 1), (((m i : ℂ) ^ (μ + 1 - n)) - (i : ℂ) ^ (μ + 1 - n)) * lam ^ (m i) ∧
    sylvWeightedPowerSum (arithSeq a d k) lam μ =
      (1 / ((μ : ℂ) + 1)) *
        ∑ n ∈ Finset.range (μ + 1),
          (Nat.choose (μ + 1) n : ℂ) * (bernoulli n : ℂ) * (a : ℂ) ^ ((n : ℤ) - 1) *
            ∑ i ∈ Finset.Icc 1 (a - 1), ((m i : ℂ) ^ (μ + 1 - n)) * lam ^ (m i) +
      (((-1 : ℂ) ^ (μ + 1)) / (lam - 1) ^ (μ + 1)) *
        ∑ j ∈ Finset.range μ, (eulerian μ j : ℂ) * lam ^ (j + 1)

/-- Theorem 6 (th:wpw-arith-a1): Weighted power sum when lambda^a = 1 and lambda^d != 1. -/
def claim_8 : Prop :=
  ∀ (a d k q r μ : ℕ) (lam : ℂ),
    0 < a → 0 < d → Nat.gcd a d = 1 → 2 ≤ k → k ≤ a →
    a - 1 = q * (k - 1) + r → r < k - 1 →
    lam ≠ 0 → lam ^ a = 1 → lam ^ d ≠ 1 → 1 ≤ μ →
    let D : ℕ → ℕ → ℂ := fun ell j => lam ^ (j * d) * (j : ℂ) ^ ell
    sylvWeightedPowerSum (arithSeq a d k) lam μ =
      (1 / ((μ : ℂ) + 1)) *
        ∑ n ∈ Finset.range (μ + 1),
          (Nat.choose (μ + 1) n : ℂ) * (bernoulli n : ℂ) * (a : ℂ) ^ ((n : ℤ) - 1) *
            ∑ ell ∈ Finset.range (μ + 1 - n + 1),
              (Nat.choose (μ + 1 - n) ell : ℂ) * (d : ℂ) ^ ell *
                (∑ s ∈ Finset.Icc 1 q,
                  ((s * a : ℕ) : ℂ) ^ (μ + 1 - n - ell) *
                    ∑ j ∈ Finset.Icc ((s - 1) * (k - 1) + 1) (s * (k - 1)), D ell j +
                 ((q + 1) * a : ℂ) ^ (μ + 1 - n - ell) *
                   ∑ j ∈ Finset.Icc (q * (k - 1) + 1) (q * (k - 1) + r), D ell j) +
      (((-1 : ℂ) ^ (μ + 1)) / (lam - 1) ^ (μ + 1)) *
        ∑ j ∈ Finset.range μ, (eulerian μ j : ℂ) * lam ^ (j + 1)

/- Counterexample for claim_6 (th:wpw-arith-d1): a=3, d=2, k=2, lam=-1, mu=1 gives -2 != -11/4 -/

private lemma repCount_3_5_step (m : ℕ) : repCount2204 [3, 5] m ≤ repCount2204 [3, 5] (m + 3) := by
  simp only [repCount2204, OfNat.ofNat_ne_zero, ↓reduceIte]
  conv_rhs => rw [show (m + 3) / 3 + 1 = 1 + (m / 3 + 1) by omega, Finset.sum_range_add]
  have hle : (∑ x ∈ Finset.range (m / 3 + 1), repCount2204 [5] (m - 3 * x)) ≤
      ∑ x ∈ Finset.range (m / 3 + 1), repCount2204 [5] (m + 3 - 3 * (1 + x)) := by
    refine Finset.sum_le_sum fun x _ => ?_
    exact le_of_eq (congrArg (repCount2204 [5]) (by omega))
  exact le_trans hle (Nat.le_add_left _ _)

private lemma repCount_3_5_pos_of_ge_8 (n : ℕ) (hn : 8 ≤ n) : 0 < repCount2204 [3, 5] n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h11 : n < 11
    · interval_cases n <;> decide
    · have hsub := ih (n - 3) (by omega) (by omega)
      have hstep := repCount_3_5_step (n - 3)
      rw [show n - 3 + 3 = n by omega] at hstep
      omega

theorem refute_claim_6 : ¬ claim_6 := by
  intro h
  have hspec := h 3 2 2 2 0 1 (-1 : ℂ) (by norm_num) (by norm_num) (by decide) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hnr : nrSet [3, 5] = ({1, 2, 4, 7} : Finset ℕ) := by
    ext n
    simp only [nrSet, Set.mem_setOf_eq, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hn0, hrep⟩
      have hn8 : n < 8 := by
        by_contra hge
        have := repCount_3_5_pos_of_ge_8 n (by omega)
        omega
      interval_cases n <;> first | (left; rfl) | (right; left; rfl) | (right; right; left; rfl) |
        (right; right; right; rfl) | omega | (exfalso; revert hrep; decide)
    · rintro (rfl | rfl | rfl | rfl) <;> refine ⟨by norm_num, by decide⟩
  have harith : arithSeq 3 2 2 = [3, 5] := by decide
  rw [harith] at hspec
  have heq_set : (↑({1, 2, 4, 7} : Finset ℕ) : Set ℕ) = nrSet [3, 5] := hnr.symm
  have hlhs : sylvWeightedPowerSum [3, 5] (-1 : ℂ) 1 = -2 := by
    unfold sylvWeightedPowerSum
    rw [← (Set.equivOfEq heq_set).tsum_eq (fun n => (-1 : ℂ) ^ (n : ℕ) * ((n : ℕ) : ℂ) ^ 1)]
    simp only [Set.equivOfEq_apply]
    change (∑' (c : ({1, 2, 4, 7} : Finset ℕ)), (-1 : ℂ) ^ (c : ℕ) * ((c : ℕ) : ℂ) ^ 1) = -2
    rw [Finset.tsum_subtype ({1, 2, 4, 7} : Finset ℕ) (fun n : ℕ => (-1 : ℂ) ^ n * (n : ℂ) ^ 1)]
    norm_num
  rw [hlhs] at hspec
  have hIcc12 : Finset.Icc 1 2 = ({1, 2} : Finset ℕ) := by decide
  rw [hIcc12] at hspec
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    Finset.sum_pair (by norm_num : (1 : ℕ) ≠ 2), eulerian] at hspec
  norm_num [bernoulli_zero, bernoulli_one] at hspec


/- Shared Frobenius/residue-system helpers and proofs for 2204.07325 -/

private lemma repCount2204_ne_zero_iff (A : List ℕ) (hpos : ∀ a ∈ A, 0 < a) (n : ℕ) :
    repCount2204 A n ≠ 0 ↔ ∃ c : Fin A.length → ℕ, ∑ j : Fin A.length, A.get j * c j = n := by
  induction A generalizing n with
  | nil =>
    simp only [repCount2204, List.length_nil]
    constructor
    · intro h
      split_ifs at h with hn0
      · exact ⟨fun j => Fin.elim0 j, by simp [hn0]⟩
      · exact absurd rfl h
    · rintro ⟨_, hc⟩
      simp only [Finset.univ_eq_empty, Finset.sum_empty] at hc
      simp [← hc]
  | @cons a as ih =>
    have ha : 0 < a := hpos a List.mem_cons_self
    have has : ∀ x ∈ as, 0 < x := fun x hx => hpos x (List.mem_cons_of_mem a hx)
    simp only [repCount2204, Nat.ne_of_gt ha, ↓reduceIte, ne_eq, Finset.sum_eq_zero_iff,
      Finset.mem_range, not_forall]
    constructor
    · rintro ⟨k, hk, hrec⟩
      obtain ⟨c, hc⟩ := (ih has (n - a * k)).mp hrec
      refine ⟨Fin.cases k c, ?_⟩
      simp only [List.length_cons] at hc ⊢
      rw [Fin.sum_univ_succ]
      have hkn : a * k ≤ n := by
        by_contra hlt
        have h1 : n < a * k := Nat.lt_of_not_le hlt
        have h2 : n / a < k := Nat.div_lt_of_lt_mul h1
        exact absurd h2 (not_lt.mpr (Nat.le_of_lt_succ hk))
      simp only [List.get_eq_getElem, Fin.val_zero, Fin.val_succ,
        List.getElem_cons_zero, List.getElem_cons_succ, Fin.cases_zero, Fin.cases_succ]
      simp only [List.get_eq_getElem] at hc
      omega
    · rintro ⟨c, hc⟩
      simp only [List.length_cons] at c hc
      rw [Fin.sum_univ_succ] at hc
      simp only [List.get_eq_getElem, Fin.val_zero, Fin.val_succ,
        List.getElem_cons_zero, List.getElem_cons_succ] at hc
      refine ⟨c 0, ?_, (ih has (n - a * c 0)).mpr ⟨fun j => c j.succ, ?_⟩⟩
      · have hle : a * c 0 ≤ n := le_trans (Nat.le_add_right _ _) (le_of_eq hc)
        have := Nat.div_le_div_right hle (c := a)
        rw [Nat.mul_div_cancel_left _ ha] at this
        omega
      · simp only [List.get_eq_getElem]; omega

private lemma repCount2204_add_head {A : List ℕ} (hAne : A ≠ []) (hpos : ∀ a ∈ A, 0 < a) {n : ℕ}
    (hn : repCount2204 A n ≠ 0) : repCount2204 A (n + A.head!) ≠ 0 := by
  rw [repCount2204_ne_zero_iff A hpos] at hn ⊢
  obtain ⟨c, hc⟩ := hn
  have hlen : 0 < A.length := List.length_pos_of_ne_nil hAne
  refine ⟨fun j => if j.val = 0 then c j + 1 else c j, ?_⟩
  have hsplit : ∀ f : Fin A.length → ℕ,
      (∑ j : Fin A.length, f j) = f ⟨0, hlen⟩ + ∑ j ∈ Finset.univ.erase ⟨0, hlen⟩, f j :=
    fun f => (Finset.add_sum_erase Finset.univ f (Finset.mem_univ _)).symm
  rw [hsplit]
  rw [hsplit (fun j => A.get j * c j)] at hc
  have hcongr : (∑ j ∈ Finset.univ.erase ⟨0, hlen⟩,
      A.get j * (if j.val = 0 then c j + 1 else c j)) =
      ∑ j ∈ Finset.univ.erase ⟨0, hlen⟩, A.get j * c j := by
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj0 : j.val ≠ 0 := fun h0 => (Finset.mem_erase.mp hj).1 (Fin.ext h0)
    simp [hj0]
  have hhead : A.get ⟨0, hlen⟩ = A.head! := by
    cases A with
    | nil => exact absurd rfl hAne
    | cons x _ => rfl
  simp only [↓reduceIte, mul_add, mul_one, hcongr, hhead] at hc ⊢
  omega

private lemma repCount2204_add_mul_head {A : List ℕ} (hAne : A ≠ []) (hpos : ∀ a ∈ A, 0 < a)
    {n : ℕ} (k : ℕ) (hn : repCount2204 A n ≠ 0) : repCount2204 A (n + k * A.head!) ≠ 0 := by
  induction k with
  | zero => simpa using hn
  | succ k ih =>
    rw [show n + (k + 1) * A.head! = (n + k * A.head!) + A.head! by ring]
    exact repCount2204_add_head hAne hpos ih

private lemma repCount2204_mul_head {A : List ℕ} (hAne : A ≠ []) (hpos : ∀ a ∈ A, 0 < a)
    (k : ℕ) : repCount2204 A (k * A.head!) ≠ 0 := by
  have h0 : repCount2204 A 0 ≠ 0 := by
    rw [repCount2204_ne_zero_iff A hpos]
    exact ⟨fun _ => 0, by simp⟩
  simpa using repCount2204_add_mul_head hAne hpos k h0

private noncomputable def nrFinset (A : List ℕ) (m : ℕ → ℕ) : Finset ℕ :=
  (Finset.Icc 1 (A.head! - 1)).biUnion fun i =>
    (Finset.range ((m i - i) / A.head!)).image fun t => i + t * A.head!

private lemma nrSet_eq_nrFinset {A : List ℕ} {m : ℕ → ℕ}
    (hAne : A ≠ []) (hpos : ∀ a ∈ A, 0 < a) (hmin : IsMinRes A m) :
    nrSet A = ↑(nrFinset A m) := by
  let a1 := A.head!
  have ha1 : 0 < a1 := by
    cases A with
    | nil => exact absurd rfl hAne
    | cons x _ => exact hpos x List.mem_cons_self
  ext n
  simp only [nrSet, Set.mem_setOf_eq, Finset.mem_coe, nrFinset, Finset.mem_biUnion,
    Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨hn0, hrep⟩
    let i := n % a1
    let t := n / a1
    have hdiv : i + t * a1 = n := by dsimp [i, t]; rw [mul_comm]; exact Nat.mod_add_div n a1
    have hi_lt : i < a1 := Nat.mod_lt n ha1
    have hi_pos : 1 ≤ i := by
      by_contra h0
      have hi0 : i = 0 := by omega
      have hnt : n = t * a1 := by omega
      rw [hnt] at hrep
      exact repCount2204_mul_head hAne hpos t hrep
    refine ⟨i, ⟨hi_pos, by omega⟩, t, ?_, hdiv⟩
    obtain ⟨hmi_pos, hmi_mod, hmi_rep, _⟩ := hmin.2 i hi_pos hi_lt
    have hmi_eq : i + ((m i - i) / a1) * a1 = m i := by
      have hmod := Nat.mod_add_div (m i) a1
      rw [hmi_mod] at hmod
      have hle : i ≤ m i := by
        by_contra hlt
        have : m i < a1 := by omega
        rw [Nat.mod_eq_of_lt this] at hmi_mod
        omega
      have hdiv_eq : (m i - i) / a1 = m i / a1 := by
        rw [mul_comm] at hmod
        have hsub : m i - i = (m i / a1) * a1 := by omega
        rw [hsub, Nat.mul_div_cancel _ ha1]
      rw [hdiv_eq, mul_comm]
      exact hmod
    have hn_lt : n < m i := by
      by_contra hge
      have hle : m i ≤ n := by omega
      have hdiff : n = m i + (t - (m i - i) / a1) * a1 := by
        have ht_ge : (m i - i) / a1 ≤ t := by nlinarith
        have hmul_le : ((m i - i) / a1) * a1 ≤ t * a1 := Nat.mul_le_mul_right a1 ht_ge
        rw [Nat.sub_mul]
        omega
      rw [hdiff] at hrep
      exact repCount2204_add_mul_head hAne hpos _ hmi_rep hrep
    by_contra hge
    have hlt_mul : t * a1 < ((m i - i) / a1) * a1 := by omega
    exact absurd (Nat.lt_of_mul_lt_mul_right hlt_mul) hge
  · rintro ⟨i, ⟨hi1, hi2⟩, t, ht, rfl⟩
    have hi_lt : i < a1 := by omega
    obtain ⟨hmi_pos, hmi_mod, _, hmi_min⟩ := hmin.2 i hi1 hi_lt
    refine ⟨by omega, ?_⟩
    by_contra hnz
    have hle : m i ≤ i + t * a1 := by
      apply hmi_min (i + t * a1) (by omega) _ hnz
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hi_lt]
    have hmi_le : m i - i ≤ t * a1 := by omega
    have hdiv_le : (m i - i) / a1 ≤ t := by
      have : ((m i - i) / a1) * a1 ≤ m i - i := Nat.div_mul_le_self _ _
      nlinarith
    dsimp only [a1] at hdiv_le
    omega

private lemma sum_nrFinset {M : Type*} [AddCommMonoid M] {A : List ℕ} {m : ℕ → ℕ}
    (hAne : A ≠ []) (hpos : ∀ a ∈ A, 0 < a) (f : ℕ → M) :
    ∑ n ∈ nrFinset A m, f n =
      ∑ i ∈ Finset.Icc 1 (A.head! - 1),
        ∑ t ∈ Finset.range ((m i - i) / A.head!), f (i + t * A.head!) := by
  let a1 := A.head!
  have ha1 : 0 < a1 := by
    cases A with
    | nil => exact absurd rfl hAne
    | cons x _ => exact hpos x List.mem_cons_self
  unfold nrFinset
  rw [Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_image]
    intro t1 _ t2 _ heq
    have : t1 * a1 = t2 * a1 := by dsimp only [a1] at heq ⊢; omega
    exact Nat.eq_of_mul_eq_mul_right ha1 this
  · intro i hi j hj hij
    dsimp [Function.onFun]
    rw [Finset.disjoint_left]
    intro x hxi hxj
    simp only [Finset.mem_image, Finset.mem_range] at hxi hxj
    obtain ⟨t1, _, rfl⟩ := hxi
    obtain ⟨t2, _, heq⟩ := hxj
    simp only [Finset.mem_coe, Finset.mem_Icc] at hi hj
    have hmod1 : (i + t1 * a1) % a1 = i := by
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    have hmod2 : (j + t2 * a1) % a1 = j := by
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    dsimp only [a1] at hmod1 hmod2
    rw [heq] at hmod2
    exact hij (hmod1.symm.trans hmod2)

private lemma raabe_bernoulli (a1 : ℕ) (ha1 : 0 < a1) (m : ℕ) :
    (Polynomial.C ((a1 : ℚ) ^ m) *
      ∑ i ∈ Finset.range a1,
        (Polynomial.bernoulli (m + 1)).comp (Polynomial.X + Polynomial.C ((i : ℚ) / (a1 : ℚ)))) =
      (Polynomial.bernoulli (m + 1)).comp (Polynomial.C (a1 : ℚ) * Polynomial.X) := by
  have ha_ne : (a1 : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt ha1
  have hpoly : ∀ k : ℕ,
      let R := Polynomial.C ((a1 : ℚ) ^ k) *
        ∑ i ∈ Finset.range a1,
          (Polynomial.bernoulli (k + 1)).comp (Polynomial.X + Polynomial.C ((i : ℚ) / (a1 : ℚ)))
      let S := (Polynomial.bernoulli (k + 1)).comp (Polynomial.C (a1 : ℚ) * Polynomial.X)
      R - Polynomial.C (R.eval 0) = S - Polynomial.C (S.eval 0) := by
    intro k
    dsimp only
    let R := Polynomial.C ((a1 : ℚ) ^ k) *
      ∑ i ∈ Finset.range a1,
        (Polynomial.bernoulli (k + 1)).comp (Polynomial.X + Polynomial.C ((i : ℚ) / (a1 : ℚ)))
    let S := (Polynomial.bernoulli (k + 1)).comp (Polynomial.C (a1 : ℚ) * Polynomial.X)
    refine Polynomial.eq_of_infinite_eval_eq _ _ ?_
    have heval : ∀ N : ℕ, (R - Polynomial.C (R.eval 0)).eval (N : ℚ) =
        (S - Polynomial.C (S.eval 0)).eval (N : ℚ) := by
      intro N
      simp only [Polynomial.eval_sub, Polynomial.eval_C]
      have hS : ∀ M : ℕ, S.eval (M : ℚ) - S.eval 0 =
          ((k : ℚ) + 1) * ∑ x ∈ Finset.range (M * a1), (x : ℚ) ^ k := by
        intro M
        have hsum := Polynomial.sum_range_pow_eq_bernoulli_sub (M * a1) k
        simp only [S, Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_X, mul_zero, Polynomial.bernoulli_eval_zero, mul_comm (a1 : ℚ) (M : ℚ)]
        rw [← Nat.cast_mul, hsum]
      have hR : R.eval (N : ℚ) - R.eval 0 =
          ((k : ℚ) + 1) * ∑ x ∈ Finset.range (N * a1), (x : ℚ) ^ k := by
        induction N with
        | zero => simp [R]
        | succ N ih =>
          have hstep : R.eval ((N + 1 : ℕ) : ℚ) - R.eval (N : ℚ) =
              ((k : ℚ) + 1) * ∑ i ∈ Finset.range a1, ((N * a1 + i : ℕ) : ℚ) ^ k := by
            simp only [R, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_finsetSum,
              Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X]
            rw [← mul_sub, ← Finset.sum_sub_distrib]
            have hterm : ∀ i ∈ Finset.range a1,
                (Polynomial.bernoulli (k + 1)).eval (((N + 1 : ℕ) : ℚ) + (i : ℚ) / (a1 : ℚ)) -
                  (Polynomial.bernoulli (k + 1)).eval ((N : ℚ) + (i : ℚ) / (a1 : ℚ)) =
                ((k : ℚ) + 1) * ((N : ℚ) + (i : ℚ) / (a1 : ℚ)) ^ k := by
              intro i _
              have := Polynomial.bernoulli_eval_one_add (k + 1) ((N : ℚ) + (i : ℚ) / (a1 : ℚ))
              rw [show (1 : ℚ) + ((N : ℚ) + (i : ℚ) / (a1 : ℚ)) = ((N + 1 : ℕ) : ℚ) + (i : ℚ) / (a1 : ℚ) by
                push_cast; ring] at this
              push_cast at this ⊢
              linarith
            rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, mul_left_comm, Finset.mul_sum]
            congr 1
            refine Finset.sum_congr rfl fun i _ => ?_
            have hpow : (a1 : ℚ) ^ k * ((N : ℚ) + (i : ℚ) / (a1 : ℚ)) ^ k =
                ((N * a1 + i : ℕ) : ℚ) ^ k := by
              rw [← mul_pow]
              congr 1
              push_cast
              field_simp [ha_ne]
            exact hpow
          have hsplit : ∑ x ∈ Finset.range ((N + 1) * a1), (x : ℚ) ^ k =
              (∑ x ∈ Finset.range (N * a1), (x : ℚ) ^ k) +
                ∑ i ∈ Finset.range a1, ((N * a1 + i : ℕ) : ℚ) ^ k := by
            rw [show (N + 1) * a1 = N * a1 + a1 by ring, Finset.sum_range_add]
          rw [hsplit, mul_add, ← ih, ← hstep]
          ring
      exact hR.trans (hS N).symm
    have hinf : Set.Infinite (Set.range (Nat.cast : ℕ → ℚ)) :=
      Set.infinite_range_of_injective Nat.cast_injective
    refine hinf.mono ?_
    rintro _ ⟨N, rfl⟩
    exact heval N
  have hnext := hpoly (m + 1)
  dsimp only at hnext
  have hderiv := congrArg Polynomial.derivative hnext
  simp only [Polynomial.derivative_sub, Polynomial.derivative_C, sub_zero,
    Polynomial.derivative_mul, zero_mul, zero_add, Polynomial.derivative_sum,
    Polynomial.derivative_comp, Polynomial.derivative_add, Polynomial.derivative_X,
    add_zero, one_mul, Polynomial.derivative_mul, Polynomial.derivative_X, mul_one,
    Polynomial.derivative_bernoulli_add_one] at hderiv
  have hconst : ((m : ℚ) + 2) * (a1 : ℚ) ≠ 0 := by positivity
  have hmul : Polynomial.C (((m : ℚ) + 2) * (a1 : ℚ)) *
      (Polynomial.C ((a1 : ℚ) ^ m) *
        ∑ i ∈ Finset.range a1,
          (Polynomial.bernoulli (m + 1)).comp (Polynomial.X + Polynomial.C ((i : ℚ) / (a1 : ℚ)))) =
      Polynomial.C (((m : ℚ) + 2) * (a1 : ℚ)) *
        (Polynomial.bernoulli (m + 1)).comp (Polynomial.C (a1 : ℚ) * Polynomial.X) := by
    calc Polynomial.C (((m : ℚ) + 2) * (a1 : ℚ)) *
          (Polynomial.C ((a1 : ℚ) ^ m) *
            ∑ i ∈ Finset.range a1,
              (Polynomial.bernoulli (m + 1)).comp (Polynomial.X + Polynomial.C ((i : ℚ) / (a1 : ℚ))))
        = Polynomial.C ((a1 : ℚ) ^ (m + 1)) *
            ∑ i ∈ Finset.range a1,
              ((m + 1 + 1 : ℕ) * Polynomial.bernoulli (m + 1)).comp
                (Polynomial.X + Polynomial.C ((i : ℚ) / (a1 : ℚ))) := by
          simp_rw [← mul_assoc, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [show ((m + 1 + 1 : ℕ) : Polynomial ℚ) = Polynomial.C ((m : ℚ) + 2) by
            rw [← Polynomial.C_eq_natCast]; push_cast; ring]
          rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.C_pow, pow_succ]
          simp only [← Polynomial.C_pow, ← Polynomial.C_mul, ← mul_assoc]
          congr 1
          congr 1
          ring
      _ = Polynomial.C (a1 : ℚ) *
            ((m + 1 + 1 : ℕ) * Polynomial.bernoulli (m + 1)).comp (Polynomial.C (a1 : ℚ) * Polynomial.X) := by
          simpa [Nat.cast_add, Nat.cast_one] using hderiv
      _ = Polynomial.C (((m : ℚ) + 2) * (a1 : ℚ)) *
            (Polynomial.bernoulli (m + 1)).comp (Polynomial.C (a1 : ℚ) * Polynomial.X) := by
          rw [show ((m + 1 + 1 : ℕ) : Polynomial ℚ) = Polynomial.C ((m : ℚ) + 2) by
            rw [← Polynomial.C_eq_natCast]; push_cast; ring]
          rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.C_mul]
          ring
  exact mul_left_cancel₀ (Polynomial.C_ne_zero.mpr hconst) hmul

private lemma raabe_bernoulli_eval_zero (a1 : ℕ) (ha1 : 0 < a1) (m : ℕ) :
    (a1 : ℚ) ^ m *
      ∑ i ∈ Finset.range a1, (Polynomial.bernoulli (m + 1)).eval ((i : ℚ) / (a1 : ℚ)) =
      bernoulli (m + 1) := by
  have hev := congrArg (Polynomial.eval 0) (raabe_bernoulli a1 ha1 m)
  simpa [Polynomial.bernoulli_eval_zero, Polynomial.eval_mul, Polynomial.eval_finsetSum,
    Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, zero_add] using hev

theorem prove_claim_2 : claim_2 := by
  intro A m μ hAne hpos hmin hgcd hmres a1
  have ha1_pos : 0 < a1 := by
    cases A with
    | nil => exact absurd rfl hAne
    | cons x _ => exact hpos x List.mem_cons_self
  have ha1_ne : (a1 : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt ha1_pos
  have hnr := nrSet_eq_nrFinset hAne hpos hmres
  have hsum_nr : (sylvPowerSum A μ : ℚ) =
      ∑ i ∈ Finset.Icc 1 (a1 - 1),
        ∑ t ∈ Finset.range ((m i - i) / a1), ((i + t * a1 : ℕ) : ℚ) ^ μ := by
    unfold sylvPowerSum
    rw [← (Set.equivOfEq hnr.symm).tsum_eq (fun n => (n : ℕ) ^ μ)]
    simp only [Set.equivOfEq_apply]
    have hts : (∑' n : ↥(nrFinset A m : Set ℕ), (n : ℕ) ^ μ) = ∑ n ∈ nrFinset A m, n ^ μ :=
      Finset.tsum_subtype (nrFinset A m) (fun n => n ^ μ)
    rw [hts, sum_nrFinset hAne hpos]
    push_cast
    rfl
  have hblock : ∀ i ∈ Finset.Icc 1 (a1 - 1),
      ((μ : ℚ) + 1) * ∑ t ∈ Finset.range ((m i - i) / a1), ((i + t * a1 : ℕ) : ℚ) ^ μ =
        (a1 : ℚ) ^ μ *
          ((Polynomial.bernoulli (μ + 1)).eval ((m i : ℚ) / (a1 : ℚ)) -
            (Polynomial.bernoulli (μ + 1)).eval ((i : ℚ) / (a1 : ℚ))) := by
    intro i hi
    have hi_lt : i < a1 := by simp only [Finset.mem_Icc] at hi; omega
    have hi_ge : 1 ≤ i := (Finset.mem_Icc.mp hi).1
    obtain ⟨_, hmi_mod, _, _⟩ := hmres.2 i hi_ge hi_lt
    have hmi_eq : ((m i - i) / a1 : ℕ) + (i : ℚ) / (a1 : ℚ) = (m i : ℚ) / (a1 : ℚ) := by
      have hdiv : i + ((m i - i) / a1) * a1 = m i := by
        have hm := Nat.mod_add_div (m i) a1
        rw [hmi_mod] at hm
        have hle : i ≤ m i := by
          by_contra hlt
          have : m i < a1 := by omega
          rw [Nat.mod_eq_of_lt this] at hmi_mod
          omega
        have hdiv_eq : (m i - i) / a1 = m i / a1 := by
          rw [mul_comm] at hm
          have hsub : m i - i = (m i / a1) * a1 := by omega
          rw [hsub, Nat.mul_div_cancel _ ha1_pos]
        rw [hdiv_eq, mul_comm]
        exact hm
      have hdiv_cast : (m i : ℚ) = (i : ℚ) + ((m i - i) / a1 : ℕ) * (a1 : ℚ) := by
        exact_mod_cast hdiv.symm
      rw [hdiv_cast]
      field_simp [ha1_ne]
      ring
    rw [← hmi_eq]
    have hind : ∀ q : ℕ,
        ((μ : ℚ) + 1) * ∑ t ∈ Finset.range q, ((i + t * a1 : ℕ) : ℚ) ^ μ =
          (a1 : ℚ) ^ μ *
            ((Polynomial.bernoulli (μ + 1)).eval ((q : ℚ) + (i : ℚ) / (a1 : ℚ)) -
              (Polynomial.bernoulli (μ + 1)).eval ((i : ℚ) / (a1 : ℚ))) := by
      intro q
      induction q with
      | zero => simp
      | succ q ih =>
        rw [Finset.sum_range_succ, mul_add, ih]
        have hstep := Polynomial.bernoulli_eval_one_add (μ + 1) ((q : ℚ) + (i : ℚ) / (a1 : ℚ))
        rw [show (1 : ℚ) + ((q : ℚ) + (i : ℚ) / (a1 : ℚ)) = ((q + 1 : ℕ) : ℚ) + (i : ℚ) / (a1 : ℚ) by
          push_cast; ring] at hstep
        have hpow : (a1 : ℚ) ^ μ * ((q : ℚ) + (i : ℚ) / (a1 : ℚ)) ^ μ =
            ((i + q * a1 : ℕ) : ℚ) ^ μ := by
          rw [← mul_pow]
          congr 1
          push_cast
          field_simp [ha1_ne]
          ring
        rw [hstep]
        simp only [Nat.add_sub_cancel] at hstep ⊢
        push_cast at hpow ⊢
        rw [show (a1 : ℚ) ^ μ * ((Polynomial.bernoulli (μ + 1)).eval ((q : ℚ) + (i : ℚ) / (a1 : ℚ)) +
              ((μ : ℚ) + 1) * ((q : ℚ) + (i : ℚ) / (a1 : ℚ)) ^ μ -
              (Polynomial.bernoulli (μ + 1)).eval ((i : ℚ) / (a1 : ℚ))) =
            (a1 : ℚ) ^ μ * ((Polynomial.bernoulli (μ + 1)).eval ((q : ℚ) + (i : ℚ) / (a1 : ℚ)) -
              (Polynomial.bernoulli (μ + 1)).eval ((i : ℚ) / (a1 : ℚ))) +
            ((μ : ℚ) + 1) * ((a1 : ℚ) ^ μ * ((q : ℚ) + (i : ℚ) / (a1 : ℚ)) ^ μ) by ring, hpow]
    exact hind ((m i - i) / a1)
  have hmul : ((μ : ℚ) + 1) * (sylvPowerSum A μ : ℚ) =
      ∑ kap ∈ Finset.range (μ + 1),
        (Nat.choose (μ + 1) kap : ℚ) * bernoulli kap * (a1 : ℚ) ^ ((kap : ℤ) - 1) *
          ∑ i ∈ Finset.Icc 1 (a1 - 1), (m i : ℚ) ^ (μ + 1 - kap) +
      bernoulli (μ + 1) * ((a1 : ℚ) ^ (μ + 1) - 1) := by
    rw [hsum_nr, Finset.mul_sum, Finset.sum_congr rfl hblock]
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, mul_sub]
    have hm_expand : (a1 : ℚ) ^ μ *
        ∑ i ∈ Finset.Icc 1 (a1 - 1), (Polynomial.bernoulli (μ + 1)).eval ((m i : ℚ) / (a1 : ℚ)) =
        ∑ kap ∈ Finset.range (μ + 1),
          (Nat.choose (μ + 1) kap : ℚ) * bernoulli kap * (a1 : ℚ) ^ ((kap : ℤ) - 1) *
            ∑ i ∈ Finset.Icc 1 (a1 - 1), (m i : ℚ) ^ (μ + 1 - kap) +
          ((a1 : ℚ) - 1) * (a1 : ℚ) ^ μ * bernoulli (μ + 1) := by
      have hev : ∀ i ∈ Finset.Icc 1 (a1 - 1),
          (a1 : ℚ) ^ μ * (Polynomial.bernoulli (μ + 1)).eval ((m i : ℚ) / (a1 : ℚ)) =
            ∑ kap ∈ Finset.range (μ + 1),
              (Nat.choose (μ + 1) kap : ℚ) * bernoulli kap * (a1 : ℚ) ^ ((kap : ℤ) - 1) *
                (m i : ℚ) ^ (μ + 1 - kap) +
            (a1 : ℚ) ^ μ * bernoulli (μ + 1) := by
        intro i _
        rw [Polynomial.bernoulli_def, Polynomial.eval_finsetSum]
        simp only [Polynomial.eval_monomial]
        rw [← Finset.sum_range_reflect _ (μ + 2), Finset.sum_range_succ, mul_add]
        simp only [show μ + 2 - 1 - (μ + 1) = 0 by omega, Nat.sub_zero,
          pow_zero, mul_one, Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, one_mul, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun kap hkap => ?_
        have hkap_le : kap ≤ μ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hkap)
        have hsub1 : μ + 1 - (μ + 2 - 1 - kap) = kap := by omega
        have hexp1 : μ + 2 - 1 - kap = μ + 1 - kap := by omega
        rw [hsub1, hexp1, Nat.choose_symm (by omega : kap ≤ μ + 1), div_pow]
        have hz : (a1 : ℚ) ^ μ / (a1 : ℚ) ^ (μ + 1 - kap) = (a1 : ℚ) ^ ((kap : ℤ) - 1) := by
          rw [← zpow_natCast (a1 : ℚ) μ, ← zpow_natCast (a1 : ℚ) (μ + 1 - kap), ← zpow_sub₀ ha1_ne]
          congr 1
          omega
        rw [← hz]
        ring
      rw [Finset.mul_sum, Finset.sum_congr rfl hev, Finset.sum_add_distrib, Finset.sum_comm]
      congr 1
      · refine Finset.sum_congr rfl fun kap _ => ?_
        rw [← Finset.mul_sum]
      · simp only [Finset.sum_const, Nat.card_Icc, add_tsub_cancel_right]
        rw [nsmul_eq_mul, Nat.cast_sub (by omega), Nat.cast_one]
        ring
    have hi_sum : (a1 : ℚ) ^ μ *
        ∑ i ∈ Finset.Icc 1 (a1 - 1), (Polynomial.bernoulli (μ + 1)).eval ((i : ℚ) / (a1 : ℚ)) =
        bernoulli (μ + 1) - (a1 : ℚ) ^ μ * bernoulli (μ + 1) := by
      have hraabe := raabe_bernoulli_eval_zero a1 ha1_pos μ
      have hsplit : Finset.range a1 = insert 0 (Finset.Icc 1 (a1 - 1)) := by
        ext x
        simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
        omega
      rw [hsplit, Finset.sum_insert (by simp), Nat.cast_zero, zero_div,
        Polynomial.bernoulli_eval_zero, mul_add] at hraabe
      linarith
    rw [hm_expand, hi_sum]
    ring
  have hmu1 : ((μ : ℚ) + 1) ≠ 0 := by positivity
  apply mul_left_cancel₀ hmu1
  rw [hmul]
  field_simp [hmu1]


theorem prove_claim_1 : claim_1 := by
  intro A m hAne hpos hle _ hmin a1
  have ha1 : 0 < a1 := by
    cases A with
    | nil => exact absurd rfl hAne
    | cons x _ => exact hpos x List.mem_cons_self
  have ha1_ne : (a1 : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt ha1
  have hm_ge : ∀ i ∈ Finset.Icc 1 (a1 - 1), a1 + i ≤ m i := by
    intro i hi
    simp only [Finset.mem_Icc] at hi
    obtain ⟨_, hmi_mod, hmi_rep, _⟩ := hmin.2 i hi.1 (by omega)
    rw [repCount2204_ne_zero_iff A hpos] at hmi_rep
    obtain ⟨c, hc⟩ := hmi_rep
    have hcj : ∃ j : Fin A.length, 0 < c j := by
      by_contra h0
      push_neg at h0
      have hsum0 : ∑ j : Fin A.length, A.get j * c j = 0 :=
        Finset.sum_eq_zero fun j _ => by simp [Nat.eq_zero_of_le_zero (h0 j)]
      omega
    obtain ⟨j, hj⟩ := hcj
    have haj : a1 ≤ A.get j := hle (A.get j) (List.get_mem _ _)
    have hterm : A.get j * c j ≤ ∑ x : Fin A.length, A.get x * c x :=
      Finset.single_le_sum (f := fun x => A.get x * c x) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    have hle_a1 : a1 ≤ m i := by nlinarith
    have hmod_div := Nat.mod_add_div (m i) a1
    rw [hmi_mod] at hmod_div
    have hdiv_pos : 1 ≤ m i / a1 := Nat.div_pos hle_a1 ha1
    have hmul : 1 * a1 ≤ (m i / a1) * a1 := Nat.mul_le_mul_right a1 hdiv_pos
    rw [mul_comm] at hmod_div
    omega
  have hfrob : frobNum A = (((Finset.Icc 1 (a1 - 1)).sup m : ℕ) : ℤ) - (a1 : ℤ) := by
    by_cases ha1_1 : a1 = 1
    · have hset : {n : ℤ | (if 0 ≤ n then repCount2204 A n.toNat else 0) = 0} = {n : ℤ | n < 0} := by
        ext n
        simp only [Set.mem_setOf_eq]
        by_cases hn : 0 ≤ n
        · simp only [hn, ↓reduceIte]
          have hrep : repCount2204 A n.toNat ≠ 0 := by
            dsimp [a1] at ha1_1
            simpa [ha1_1] using repCount2204_mul_head hAne hpos n.toNat
          simp only [hrep, false_iff]
          omega
        · simp only [hn, ↓reduceIte, not_le.mp hn]
      have hsSup : sSup {n : ℤ | n < 0} = -1 :=
        IsGreatest.csSup_eq ⟨by simp, fun y hy => by simp only [Set.mem_setOf_eq] at hy; omega⟩
      have hIcc : Finset.Icc 1 (a1 - 1) = ∅ := by simp [ha1_1]
      unfold frobNum
      rw [hset, hsSup, hIcc, ha1_1]
      simp
    · have hne_Icc : (Finset.Icc 1 (a1 - 1)).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
      obtain ⟨i0, hi0_mem, hi0_eq⟩ := Finset.exists_mem_eq_sup (Finset.Icc 1 (a1 - 1)) hne_Icc m
      have hi0_ge := hm_ge i0 hi0_mem
      simp only [Finset.mem_Icc] at hi0_mem
      have hg : IsGreatest {n : ℤ | (if 0 ≤ n then repCount2204 A n.toNat else 0) = 0}
          ((((Finset.Icc 1 (a1 - 1)).sup m : ℕ) : ℤ) - (a1 : ℤ)) := by
        refine ⟨?_, ?_⟩
        · simp only [Set.mem_setOf_eq, hi0_eq]
          have hnn : 0 ≤ (m i0 : ℤ) - (a1 : ℤ) := by omega
          have htoNat : ((m i0 : ℤ) - (a1 : ℤ)).toNat = m i0 - a1 := by omega
          simp only [hnn, ↓reduceIte, htoNat]
          by_contra hnz
          obtain ⟨_, hmi0_mod, _, hmi0_min⟩ := hmin.2 i0 hi0_mem.1 (by omega)
          have hmod_sub : (m i0 - a1) % a1 = i0 := by
            have hadd : m i0 - a1 + a1 = m i0 := by omega
            have := congrArg (fun z => z % a1) hadd
            rw [Nat.add_mod_right] at this
            exact this.trans hmi0_mod
          have hle_m := hmi0_min (m i0 - a1) (by omega) hmod_sub hnz
          omega
        · intro n hn
          simp only [Set.mem_setOf_eq] at hn
          by_contra hlt
          push_neg at hlt
          have hn_pos : 0 < n := by omega
          have hn0 : 0 ≤ n := by omega
          simp only [hn0, ↓reduceIte] at hn
          let k := n.toNat
          have hk_pos : 0 < k := by omega
          by_cases hdiv : k % a1 = 0
          · have hk_eq : k = (k / a1) * a1 := by
              have := Nat.div_add_mod k a1
              rw [hdiv] at this
              nlinarith
            have hrep := repCount2204_mul_head hAne hpos (k / a1)
            rw [← hk_eq] at hrep
            exact hrep hn
          · let i := k % a1
            have hi_mem : i ∈ Finset.Icc 1 (a1 - 1) := by
              simp only [Finset.mem_Icc]
              have := Nat.mod_lt k ha1
              omega
            have hmi_le_sup : m i ≤ (Finset.Icc 1 (a1 - 1)).sup m := Finset.le_sup hi_mem
            have hmi_lt : m i < k + a1 := by omega
            obtain ⟨_, hmi_mod, hmi_rep, _⟩ := hmin.2 i (Finset.mem_Icc.mp hi_mem).1 (Nat.mod_lt k ha1)
            have hk_div : m i ≤ k := by
              have h1 := Nat.div_add_mod k a1
              have h2 := Nat.div_add_mod (m i) a1
              change a1 * (k / a1) + i = k at h1
              rw [hmi_mod] at h2
              have : m i / a1 ≤ k / a1 := by
                by_contra hgt
                have : k / a1 + 1 ≤ m i / a1 := by omega
                nlinarith
              nlinarith
            have hk_eq : k = m i + (k / a1 - m i / a1) * a1 := by
              have h1 := Nat.div_add_mod k a1
              have h2 := Nat.div_add_mod (m i) a1
              change a1 * (k / a1) + i = k at h1
              rw [hmi_mod] at h2
              rw [mul_comm a1 _] at h1 h2
              have hdiv_le : m i / a1 ≤ k / a1 := by
                by_contra hgt
                have : k / a1 + 1 ≤ m i / a1 := by omega
                nlinarith
              have hsub : (k / a1 - m i / a1) * a1 = (k / a1) * a1 - (m i / a1) * a1 :=
                Nat.sub_mul _ _ _
              have hmul_le : (m i / a1) * a1 ≤ (k / a1) * a1 := Nat.mul_le_mul_right a1 hdiv_le
              rw [hsub]
              omega
            have hrep := repCount2204_add_mul_head hAne hpos (k / a1 - m i / a1) hmi_rep
            rw [← hk_eq] at hrep
            exact hrep hn
      exact hg.csSup_eq
  have hnr := nrSet_eq_nrFinset hAne hpos hmin
  have hsylv_num : sylvNum A = sylvPowerSum A 0 := by
    unfold sylvNum sylvPowerSum
    rw [hnr, Set.ncard_coe_finset]
    have hts : (∑' n : ↥(nrFinset A m : Set ℕ), (n : ℕ) ^ 0) = ∑ n ∈ nrFinset A m, n ^ 0 :=
      Finset.tsum_subtype (nrFinset A m) (fun n : ℕ => n ^ 0)
    rw [hts]
    simp
  have hsylv_sum : sylvSum A = sylvPowerSum A 1 := by
    unfold sylvSum sylvPowerSum
    refine tsum_congr fun n => ?_
    simp
  have hc0 := prove_claim_2 A m 0 hAne hpos hle ‹_› hmin
  have hc1 := prove_claim_2 A m 1 hAne hpos hle ‹_› hmin
  refine ⟨hfrob, ?_, ?_⟩
  · rw [hsylv_num, hc0]
    dsimp only [a1]
    simp only [Nat.cast_zero, zero_add, div_one, Finset.range_one, Finset.sum_singleton,
      Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, bernoulli_zero, mul_one, zero_sub, pow_one, one_mul,
      bernoulli_one, zpow_neg_one]
    ring
  · rw [hsylv_sum, hc1]
    dsimp only [a1]
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.choose_zero_right, Nat.cast_one, bernoulli_zero, mul_one, Nat.cast_zero,
      zero_sub, zpow_neg_one, Nat.reduceAdd, Nat.reduceSub, pow_two,
      Nat.choose_one_right, bernoulli_one, zpow_zero, pow_one, bernoulli_two]
    push_cast
    field_simp [ha1_ne]
    ring

private lemma arithSeq_ne_nil {a d k : ℕ} (hk : 2 ≤ k) : arithSeq a d k ≠ [] := by
  unfold arithSeq
  simp only [ne_eq, List.map_eq_nil_iff, List.range_eq_nil]
  omega

private lemma arithSeq_head! {a d k : ℕ} (hk : 2 ≤ k) : (arithSeq a d k).head! = a := by
  have hk0 : k = (k - 1) + 1 := by omega
  unfold arithSeq
  rw [show List.range k = 0 :: (List.range (k - 1)).map Nat.succ by
    conv_lhs => rw [hk0]
    clear hk0
    induction (k - 1) with
    | zero => rfl
    | succ n ih =>
      conv_lhs => rw [List.range_succ, ih]
      rw [List.cons_append, List.range_succ, List.map_append, List.map_singleton]]
  simp

private lemma arithSeq_pos {a d k : ℕ} (ha : 0 < a) : ∀ x ∈ arithSeq a d k, 0 < x := by
  intro x hx
  simp only [arithSeq, List.mem_map, List.mem_range] at hx
  obtain ⟨i, _, rfl⟩ := hx
  omega

private lemma arithSeq_head_le {a d k : ℕ} (hk : 2 ≤ k) :
    ∀ x ∈ arithSeq a d k, (arithSeq a d k).head! ≤ x := by
  intro x hx
  rw [arithSeq_head! hk]
  simp only [arithSeq, List.mem_map, List.mem_range] at hx
  obtain ⟨i, _, rfl⟩ := hx
  omega

private lemma arithSeq_gcd {a d k : ℕ} (hgcd : Nat.gcd a d = 1) (hk : 2 ≤ k) :
    (arithSeq a d k).foldr Nat.gcd 0 = 1 := by
  apply Nat.eq_one_of_dvd_one
  have hfold_dvd : ∀ (L : List ℕ) (x : ℕ), x ∈ L → L.foldr Nat.gcd 0 ∣ x := by
    intro L x hx
    induction L with
    | nil => exact absurd hx (by simp)
    | cons y ys ih =>
      simp only [List.mem_cons] at hx
      simp only [List.foldr_cons]
      rcases hx with rfl | hxs
      · exact Nat.gcd_dvd_left _ _
      · exact dvd_trans (Nat.gcd_dvd_right _ _) (ih hxs)
  have h0 : a ∈ arithSeq a d k := by
    simp only [arithSeq, List.mem_map, List.mem_range]
    exact ⟨0, by omega, by simp⟩
  have h1 : a + d ∈ arithSeq a d k := by
    simp only [arithSeq, List.mem_map, List.mem_range]
    exact ⟨1, by omega, by simp⟩
  have ha_dvd := hfold_dvd _ _ h0
  have had_dvd := hfold_dvd _ _ h1
  have hd_dvd : (arithSeq a d k).foldr Nat.gcd 0 ∣ d := (Nat.dvd_add_right ha_dvd).mp had_dvd
  rw [← hgcd]
  exact Nat.dvd_gcd ha_dvd hd_dvd

private def invD (a d i : ℕ) : ℕ :=
  (i * (Nat.gcdA d a % (a : ℤ)).toNat) % a

private lemma invD_mul_d {a d : ℕ} (ha : 0 < a) (hgcd : Nat.gcd a d = 1) (i : ℕ) (hi : i < a) :
    (invD a d i * d) % a = i := by
  have haZ : (0 : ℤ) < a := by exact_mod_cast ha
  have hu_nn : 0 ≤ Nat.gcdA d a % (a : ℤ) := Int.emod_nonneg _ (ne_of_gt haZ)
  have hgab := Nat.gcd_eq_gcd_ab d a
  rw [Nat.gcd_comm, hgcd] at hgab
  have hcongr : ((d : ℤ) * (Nat.gcdA d a % (a : ℤ))) % (a : ℤ) = (1 : ℤ) % (a : ℤ) := by
    have h1 : ((d : ℤ) * Nat.gcdA d a + (a : ℤ) * Nat.gcdB d a) % (a : ℤ) = (1 : ℤ) % (a : ℤ) := by
      rw [← hgab]
      simp
    rw [Int.add_mul_emod_self_left] at h1
    rw [← h1, Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
  have hZ : (((invD a d i * d) % a : ℕ) : ℤ) = (i : ℤ) := by
    unfold invD
    push_cast
    rw [Int.toNat_of_nonneg hu_nn]
    calc (((i : ℤ) * (Nat.gcdA d a % (a : ℤ)) % (a : ℤ)) * (d : ℤ)) % (a : ℤ)
        = (((i : ℤ) * (Nat.gcdA d a % (a : ℤ))) * (d : ℤ)) % (a : ℤ) := by
          simp only [Int.mul_emod, Int.emod_emod]
      _ = ((i : ℤ) * ((d : ℤ) * (Nat.gcdA d a % (a : ℤ)))) % (a : ℤ) := by ring_nf
      _ = ((i : ℤ) * (((d : ℤ) * (Nat.gcdA d a % (a : ℤ))) % (a : ℤ))) % (a : ℤ) := by
          simp only [Int.mul_emod, Int.emod_emod]
      _ = ((i : ℤ) * ((1 : ℤ) % (a : ℤ))) % (a : ℤ) := by rw [hcongr]
      _ = ((i : ℤ) * 1) % (a : ℤ) := by
          simp only [Int.mul_emod, Int.emod_emod]
      _ = (i : ℤ) % (a : ℤ) := by ring_nf
      _ = (i : ℤ) := Int.emod_eq_of_lt (by omega) (by exact_mod_cast hi)
  exact_mod_cast hZ

private lemma mul_d_invD {a d : ℕ} (ha : 0 < a) (hgcd : Nat.gcd a d = 1) (j : ℕ) (hj : j < a) :
    invD a d ((j * d) % a) = j := by
  have haZ : (0 : ℤ) < a := by exact_mod_cast ha
  have hu_nn : 0 ≤ Nat.gcdA d a % (a : ℤ) := Int.emod_nonneg _ (ne_of_gt haZ)
  have hgab := Nat.gcd_eq_gcd_ab d a
  rw [Nat.gcd_comm, hgcd] at hgab
  have hcongr : ((d : ℤ) * (Nat.gcdA d a % (a : ℤ))) % (a : ℤ) = (1 : ℤ) % (a : ℤ) := by
    have h1 : ((d : ℤ) * Nat.gcdA d a + (a : ℤ) * Nat.gcdB d a) % (a : ℤ) = (1 : ℤ) % (a : ℤ) := by
      rw [← hgab]
      simp
    rw [Int.add_mul_emod_self_left] at h1
    rw [← h1, Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
  have hZ : ((invD a d ((j * d) % a) : ℕ) : ℤ) = (j : ℤ) := by
    unfold invD
    push_cast
    rw [Int.toNat_of_nonneg hu_nn]
    calc (((j : ℤ) * (d : ℤ) % (a : ℤ)) * (Nat.gcdA d a % (a : ℤ))) % (a : ℤ)
        = (((j : ℤ) * (d : ℤ)) * (Nat.gcdA d a % (a : ℤ))) % (a : ℤ) := by
          simp only [Int.mul_emod, Int.emod_emod]
      _ = ((j : ℤ) * ((d : ℤ) * (Nat.gcdA d a % (a : ℤ)))) % (a : ℤ) := by ring_nf
      _ = ((j : ℤ) * (((d : ℤ) * (Nat.gcdA d a % (a : ℤ))) % (a : ℤ))) % (a : ℤ) := by
          simp only [Int.mul_emod, Int.emod_emod]
      _ = ((j : ℤ) * ((1 : ℤ) % (a : ℤ))) % (a : ℤ) := by rw [hcongr]
      _ = ((j : ℤ) * 1) % (a : ℤ) := by
          simp only [Int.mul_emod, Int.emod_emod]
      _ = (j : ℤ) % (a : ℤ) := by ring_nf
      _ = (j : ℤ) := Int.emod_eq_of_lt (by omega) (by exact_mod_cast hj)
  exact_mod_cast hZ

private lemma invD_mem_Icc {a d : ℕ} (ha : 0 < a) (hgcd : Nat.gcd a d = 1) {i : ℕ}
    (hi : i ∈ Finset.Icc 1 (a - 1)) : invD a d i ∈ Finset.Icc 1 (a - 1) := by
  simp only [Finset.mem_Icc] at hi ⊢
  have hlt : invD a d i < a := Nat.mod_lt _ ha
  have hpos : 1 ≤ invD a d i := by
    by_contra h0
    have hzero : invD a d i = 0 := by omega
    have hmul := invD_mul_d ha hgcd i (by omega)
    rw [hzero, zero_mul, Nat.zero_mod] at hmul
    omega
  omega

private def tableM (a d k i : ℕ) : ℕ :=
  if i = 0 then 0
  else
    let j := invD a d i
    ((j - 1) / (k - 1) + 1) * a + j * d

private lemma tableM_isMinRes {a d k : ℕ} (ha : 0 < a) (_hd : 0 < d) (hgcd : Nat.gcd a d = 1)
    (hk2 : 2 ≤ k) (hka : k ≤ a) : IsMinRes (arithSeq a d k) (tableM a d k) := by
  refine ⟨rfl, ?_⟩
  rw [arithSeq_head! hk2]
  intro i hi1 hia
  have hi_ne : i ≠ 0 := by omega
  have hj_mem := invD_mem_Icc ha hgcd (Finset.mem_Icc.mpr ⟨hi1, by omega⟩)
  simp only [Finset.mem_Icc] at hj_mem
  let j := invD a d i
  let s := (j - 1) / (k - 1)
  let u := j - s * (k - 1)
  have hk1 : 0 < k - 1 := by omega
  have hdm := Nat.div_add_mod (j - 1) (k - 1)
  have hu_ge : 1 ≤ u := by
    have : (k - 1) * s ≤ j - 1 := Nat.mul_div_le (j - 1) (k - 1)
    rw [mul_comm] at this
    omega
  have hu_lt : u < k := by
    have hmod := Nat.mod_lt (j - 1) hk1
    dsimp only [s, u]
    rw [mul_comm] at hdm
    omega
  have hm_eq : tableM a d k i = (s + 1) * a + j * d := by
    simp only [tableM, hi_ne, ↓reduceIte]
    rfl
  refine ⟨by rw [hm_eq]; nlinarith, ?_, ?_, ?_⟩
  · rw [hm_eq, add_comm, Nat.add_mul_mod_self_right]
    exact invD_mul_d ha hgcd i hia
  · rw [repCount2204_ne_zero_iff (arithSeq a d k) (arithSeq_pos ha)]
    have hlen : (arithSeq a d k).length = k := by simp [arithSeq]
    refine ⟨fun idx => (if idx.val = u then 1 else 0) + (if idx.val = k - 1 then s else 0), ?_⟩
    rw [hm_eq]
    have hterm : ∀ idx : Fin (arithSeq a d k).length,
        (arithSeq a d k).get idx * ((if idx.val = u then 1 else 0) + (if idx.val = k - 1 then s else 0)) =
          (if idx.val = u then (a + u * d) else 0) +
          (if idx.val = k - 1 then s * (a + (k - 1) * d) else 0) := by
      intro idx
      have hget : (arithSeq a d k).get idx = a + idx.val * d := by
        rw [List.get_eq_getElem]
        simp only [arithSeq, List.getElem_map, List.getElem_range]
      rw [hget]
      split_ifs <;> simp_all <;> ring
    simp_rw [hterm, Finset.sum_add_distrib]
    have hsum1 : ∑ idx : Fin (arithSeq a d k).length,
        (if idx.val = u then a + u * d else 0) = a + u * d := by
      let idx0 : Fin (arithSeq a d k).length := ⟨u, by rw [hlen]; omega⟩
      rw [Finset.sum_eq_single idx0]
      · simp [idx0]
      · intro b _ hb
        have hne : b.val ≠ u := fun h => hb (Fin.ext h)
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ idx0) h
    have hsum2 : ∑ idx : Fin (arithSeq a d k).length,
        (if idx.val = k - 1 then s * (a + (k - 1) * d) else 0) = s * (a + (k - 1) * d) := by
      let idx0 : Fin (arithSeq a d k).length := ⟨k - 1, by rw [hlen]; omega⟩
      rw [Finset.sum_eq_single idx0]
      · simp [idx0]
      · intro b _ hb
        have hne : b.val ≠ k - 1 := fun h => hb (Fin.ext h)
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ idx0) h
    rw [hsum1, hsum2]
    have hj_eq : u + s * (k - 1) = j := by
      have : (k - 1) * s ≤ j - 1 := Nat.mul_div_le (j - 1) (k - 1)
      omega
    nlinarith
  · intro x hx_pos hx_mod hx_rep
    rw [repCount2204_ne_zero_iff (arithSeq a d k) (arithSeq_pos ha)] at hx_rep
    obtain ⟨c, hc⟩ := hx_rep
    let M := ∑ idx : Fin (arithSeq a d k).length, c idx
    let J := ∑ idx : Fin (arithSeq a d k).length, idx.val * c idx
    have hlen : (arithSeq a d k).length = k := by simp [arithSeq]
    have hx_eq : x = M * a + J * d := by
      have hterm : ∀ idx : Fin (arithSeq a d k).length,
          (arithSeq a d k).get idx * c idx = c idx * a + (idx.val * c idx) * d := by
        intro idx
        have hget : (arithSeq a d k).get idx = a + idx.val * d := by
          rw [List.get_eq_getElem]
          simp only [arithSeq, List.getElem_map, List.getElem_range]
        rw [hget]
        ring
      rw [← hc]
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul]
      rfl
    have hM_pos : 0 < M := by
      by_contra h0
      have hM0 : M = 0 := by omega
      have hc0 : ∀ idx : Fin (arithSeq a d k).length, c idx = 0 := by
        intro idx
        have hle : c idx ≤ M := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ idx)
        omega
      have hJ0 : J = 0 := Finset.sum_eq_zero fun idx _ => by simp [hc0 idx]
      rw [hM0, hJ0, zero_mul, zero_mul, add_zero] at hx_eq
      omega
    have hJ_le : J ≤ M * (k - 1) := by
      calc J = ∑ idx : Fin (arithSeq a d k).length, idx.val * c idx := rfl
        _ ≤ ∑ idx : Fin (arithSeq a d k).length, (k - 1) * c idx := by
            refine Finset.sum_le_sum fun idx _ => ?_
            have hidx : idx.val ≤ k - 1 := by omega
            exact Nat.mul_le_mul_right _ hidx
        _ = M * (k - 1) := by rw [← Finset.mul_sum]; ring
    have hJ_mod : J % a = j := by
      have hx_mod' : (J * d) % a = i := by
        rw [hx_eq, add_comm, Nat.add_mul_mod_self_right] at hx_mod
        exact hx_mod
      have h1 : (J % a * d) % a = (J * d) % a := Nat.mod_mul_mod J d a
      have h2 := mul_d_invD ha hgcd (J % a) (Nat.mod_lt J ha)
      rw [h1, hx_mod'] at h2
      exact h2.symm
    have hj_le_J : j ≤ J := by
      rw [← hJ_mod]
      exact Nat.mod_le J a
    have hs_lt_M : s < M := by
      have hj1 : 1 ≤ j := hj_mem.1
      have : (k - 1) * s ≤ j - 1 := Nat.mul_div_le (j - 1) (k - 1)
      rw [mul_comm] at this
      have hprod : s * (k - 1) < M * (k - 1) := by omega
      by_contra hge
      have : M * (k - 1) ≤ s * (k - 1) := Nat.mul_le_mul_right _ (by omega)
      omega
    rw [hm_eq]
    nlinarith

private lemma sum_Icc_pow_eq_bernoulli (A B l : ℕ) (hAB : A ≤ B + 1) :
    ((l : ℚ) + 1) * ∑ j ∈ Finset.Icc A B, (j : ℚ) ^ l =
      ∑ r ∈ Finset.range (l + 1),
        (Nat.choose (l + 1) r : ℚ) * bernoulli r *
          (((B + 1 : ℕ) : ℚ) ^ (l + 1 - r) - (A : ℚ) ^ (l + 1 - r)) := by
  have hsplit : (∑ j ∈ Finset.Icc A B, (j : ℚ) ^ l) + ∑ j ∈ Finset.range A, (j : ℚ) ^ l =
      ∑ j ∈ Finset.range (B + 1), (j : ℚ) ^ l := by
    rw [← Finset.sum_union]
    · congr 1
      ext x
      simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_range]
      omega
    · rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_Icc, Finset.mem_range] at hx1 hx2
      omega
  have hIcc : ∑ j ∈ Finset.Icc A B, (j : ℚ) ^ l =
      (∑ j ∈ Finset.range (B + 1), (j : ℚ) ^ l) - ∑ j ∈ Finset.range A, (j : ℚ) ^ l := by
    linarith
  have hB1 : ((l : ℚ) + 1) * ∑ j ∈ Finset.range (B + 1), (j : ℚ) ^ l =
      (Polynomial.bernoulli (l + 1)).eval ((B + 1 : ℕ) : ℚ) - bernoulli (l + 1) := by
    have hs := Polynomial.sum_range_pow_eq_bernoulli_sub (B + 1) l
    rw [hs]
  have hA1 : ((l : ℚ) + 1) * ∑ j ∈ Finset.range A, (j : ℚ) ^ l =
      (Polynomial.bernoulli (l + 1)).eval (A : ℚ) - bernoulli (l + 1) := by
    have hs := Polynomial.sum_range_pow_eq_bernoulli_sub A l
    rw [hs]
  rw [hIcc, mul_sub, hB1, hA1, sub_sub_sub_cancel_right]
  have heval : ∀ x : ℚ, (Polynomial.bernoulli (l + 1)).eval x =
      (∑ r ∈ Finset.range (l + 1), (Nat.choose (l + 1) r : ℚ) * bernoulli r * x ^ (l + 1 - r)) +
      bernoulli (l + 1) := by
    intro x
    rw [Polynomial.bernoulli_def, Polynomial.eval_finsetSum]
    simp only [Polynomial.eval_monomial]
    rw [← Finset.sum_range_reflect _ (l + 2), Finset.sum_range_succ]
    simp only [show l + 2 - 1 - (l + 1) = 0 by omega, pow_zero, mul_one,
      Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, one_mul]
    congr 1
    refine Finset.sum_congr rfl fun r hr => ?_
    have hrl : r ≤ l := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    rw [show l + 2 - 1 - r = l + 1 - r by omega, show l + 1 - (l + 1 - r) = r by omega,
      Nat.choose_symm (by omega : r ≤ l + 1)]
    ring
  rw [heval ((B + 1 : ℕ) : ℚ), heval (A : ℚ), add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  ring

private lemma sum_by_parts_geom (q M L k : ℕ) (a : ℚ) :
    (∑ s ∈ Finset.Icc 1 q, (s : ℚ) ^ M *
      (((s * (k - 1) + 1 : ℕ) : ℚ) ^ L - (((s - 1) * (k - 1) + 1 : ℕ) : ℚ) ^ L)) +
      ((q : ℚ) + 1) ^ M * (a ^ L - ((q * (k - 1) + 1 : ℕ) : ℚ) ^ L) =
    (((q : ℚ) + 1) ^ M * a ^ L - 1) -
      ∑ i ∈ Finset.Icc 1 q, (((i : ℚ) + 1) ^ M - (i : ℚ) ^ M) * (((i * (k - 1) + 1 : ℕ) : ℚ) ^ L) := by
  induction q with
  | zero =>
    simp
  | succ q ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ q + 1)]
    have ih' := ih
    simp only [Nat.cast_add, Nat.cast_one] at ih' ⊢
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ q + 1)]
    push_cast at ih' ⊢
    linarith

private lemma sum_tableM_pow {a d k : ℕ} (ha : 0 < a) (hd : 0 < d) (hgcd : Nat.gcd a d = 1)
    (hk2 : 2 ≤ k) (hka : k ≤ a) (ν : ℕ) :
    let q := (a - 1) / (k - 1)
    ∑ i ∈ Finset.Icc 1 (a - 1), (tableM a d k i : ℚ) ^ ν =
      ∑ l ∈ Finset.range (ν + 1),
        ∑ r ∈ Finset.range (l + 1),
          (Nat.choose ν l : ℚ) * (Nat.choose (l + 1) r : ℚ) *
            ((bernoulli r * (a : ℚ) ^ (ν - l) * (d : ℚ) ^ l) / ((l : ℚ) + 1)) *
            ((((q : ℚ) + 1) ^ (ν - l) * (a : ℚ) ^ (l + 1 - r) - 1) -
              ∑ i ∈ Finset.Icc 1 q,
                (((i : ℚ) + 1) ^ (ν - l) - (i : ℚ) ^ (ν - l)) *
                  (((i * (k - 1) + 1 : ℕ) : ℚ) ^ (l + 1 - r))) := by
  dsimp only
  let q := (a - 1) / (k - 1)
  have hbij : ∑ i ∈ Finset.Icc 1 (a - 1), (tableM a d k i : ℚ) ^ ν =
      ∑ j ∈ Finset.Icc 1 (a - 1), ((((j - 1) / (k - 1) + 1 : ℕ) : ℚ) * (a : ℚ) + (j : ℚ) * (d : ℚ)) ^ ν := by
    refine Finset.sum_nbij' (fun i => invD a d i) (fun j => (j * d) % a) ?_ ?_ ?_ ?_ ?_
    · intro i hi
      exact invD_mem_Icc ha hgcd hi
    · intro j hj
      simp only [Finset.mem_coe, Finset.mem_Icc] at hj ⊢
      have hlt : (j * d) % a < a := Nat.mod_lt _ ha
      have hpos : 1 ≤ (j * d) % a := by
        by_contra h0
        have hzero : (j * d) % a = 0 := by omega
        have hm := mul_d_invD ha hgcd j (by omega)
        rw [hzero] at hm
        simp [invD] at hm
        omega
      omega
    · intro i hi
      simp only [Finset.mem_coe, Finset.mem_Icc] at hi
      exact invD_mul_d ha hgcd i (by omega)
    · intro j hj
      simp only [Finset.mem_coe, Finset.mem_Icc] at hj
      exact mul_d_invD ha hgcd j (by omega)
    · intro i hi
      simp only [Finset.mem_coe, Finset.mem_Icc] at hi
      have hine : i ≠ 0 := by omega
      simp only [tableM, hine, ↓reduceIte]
      push_cast
      rfl
  rw [hbij]
  let Sblock : ℕ → Finset ℕ := fun s => Finset.Icc ((s - 1) * (k - 1) + 1) (s * (k - 1))
  let Rblock : Finset ℕ := Finset.Icc (q * (k - 1) + 1) (a - 1)
  have hk1 : 0 < k - 1 := by omega
  have hpart : Finset.Icc 1 (a - 1) = (Finset.Icc 1 q).biUnion Sblock ∪ Rblock := by
    ext j
    simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_biUnion, Sblock, Rblock]
    constructor
    · intro hj
      let s0 := (j - 1) / (k - 1) + 1
      have hq_le : q * (k - 1) ≤ a - 1 := Nat.div_mul_le_self (a - 1) (k - 1)
      by_cases hjq : j ≤ q * (k - 1)
      · left
        refine ⟨s0, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
        · dsimp [s0]; exact Nat.le_add_left 1 _
        · have hlt_q : (j - 1) / (k - 1) < q := by
            rw [Nat.div_lt_iff_lt_mul hk1]
            omega
          dsimp [s0]
          exact Nat.succ_le_of_lt hlt_q
        · have : (k - 1) * ((j - 1) / (k - 1)) ≤ j - 1 := Nat.mul_div_le _ _
          rw [mul_comm] at this
          dsimp [s0]
          omega
        · have hlt : j - 1 < ((j - 1) / (k - 1) + 1) * (k - 1) := by
            have := Nat.div_add_mod (j - 1) (k - 1)
            have := Nat.mod_lt (j - 1) hk1
            nlinarith
          dsimp [s0]
          omega
      · right
        omega
    · rintro (⟨s, hs, hjs⟩ | hjr)
      · have hq_mul : q * (k - 1) ≤ a - 1 := Nat.div_mul_le_self (a - 1) (k - 1)
        have : s * (k - 1) ≤ q * (k - 1) := Nat.mul_le_mul_right _ hs.2
        have : 1 ≤ (s - 1) * (k - 1) + 1 := by omega
        omega
      · have : 1 ≤ q * (k - 1) + 1 := by omega
        omega
  have hdisj : Disjoint ((Finset.Icc 1 q).biUnion Sblock) Rblock := by
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    simp only [Finset.mem_biUnion, Finset.mem_Icc, Sblock, Rblock] at hj1 hj2
    obtain ⟨s, hs, hjs⟩ := hj1
    have : s * (k - 1) ≤ q * (k - 1) := Nat.mul_le_mul_right _ hs.2
    omega
  have hdisj_bi : Set.PairwiseDisjoint (Finset.Icc 1 q : Set ℕ) Sblock := by
    intro s1 hs1 s2 hs2 hne
    dsimp [Function.onFun]
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    simp only [Sblock, Finset.mem_Icc] at hj1 hj2
    rcases lt_or_gt_of_ne hne with h12 | h21
    · have : s1 * (k - 1) ≤ (s2 - 1) * (k - 1) := Nat.mul_le_mul_right _ (by omega)
      omega
    · have : s2 * (k - 1) ≤ (s1 - 1) * (k - 1) := Nat.mul_le_mul_right _ (by omega)
      omega
  rw [hpart, Finset.sum_union hdisj, Finset.sum_biUnion (fun x hx y hy hxy => hdisj_bi hx hy hxy)]
  have hval_S : ∀ s ∈ Finset.Icc 1 q, ∀ j ∈ Sblock s,
      ((j - 1) / (k - 1) + 1 : ℕ) = s := by
    intro s hs j hj
    simp only [Finset.mem_Icc, Sblock] at hs hj
    have h1 : s - 1 ≤ (j - 1) / (k - 1) := (Nat.le_div_iff_mul_le hk1).mpr (by omega)
    have h2 : (j - 1) / (k - 1) < s := (Nat.div_lt_iff_lt_mul hk1).mpr (by omega)
    omega
  have hval_R : ∀ j ∈ Rblock, ((j - 1) / (k - 1) + 1 : ℕ) = q + 1 := by
    intro j hj
    simp only [Rblock, Finset.mem_Icc] at hj
    have hrem : a - 1 < (q + 1) * (k - 1) := by
      have hm := Nat.div_add_mod (a - 1) (k - 1)
      have hlt := Nat.mod_lt (a - 1) hk1
      rw [mul_comm (k - 1) _] at hm
      dsimp only [q]
      rw [Nat.add_one_mul]
      omega
    have h1 : q ≤ (j - 1) / (k - 1) := (Nat.le_div_iff_mul_le hk1).mpr (by omega)
    have h2 : (j - 1) / (k - 1) < q + 1 := (Nat.div_lt_iff_lt_mul hk1).mpr (by omega)
    omega
  have hsum_S : ∑ s ∈ Finset.Icc 1 q, ∑ j ∈ Sblock s,
      ((((j - 1) / (k - 1) + 1 : ℕ) : ℚ) * (a : ℚ) + (j : ℚ) * (d : ℚ)) ^ ν =
      ∑ s ∈ Finset.Icc 1 q, ∑ l ∈ Finset.range (ν + 1),
        (Nat.choose ν l : ℚ) * ((s : ℚ) * (a : ℚ)) ^ (ν - l) * (d : ℚ) ^ l *
          ∑ j ∈ Sblock s, (j : ℚ) ^ l := by
    refine Finset.sum_congr rfl fun s hs => ?_
    have hcon : ∑ j ∈ Sblock s,
        ((((j - 1) / (k - 1) + 1 : ℕ) : ℚ) * (a : ℚ) + (j : ℚ) * (d : ℚ)) ^ ν =
        ∑ j ∈ Sblock s, ((s : ℚ) * (a : ℚ) + (j : ℚ) * (d : ℚ)) ^ ν := by
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [hval_S s hs j hj]
    have hcomm : ∀ j : ℕ, (((s : ℚ) * (a : ℚ) + (j : ℚ) * (d : ℚ)) ^ ν) =
        (((j : ℚ) * (d : ℚ) + (s : ℚ) * (a : ℚ)) ^ ν) := fun j => by rw [add_comm]
    rw [hcon]
    simp_rw [hcomm, add_pow]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have hsum_R : ∑ j ∈ Rblock,
      ((((j - 1) / (k - 1) + 1 : ℕ) : ℚ) * (a : ℚ) + (j : ℚ) * (d : ℚ)) ^ ν =
      ∑ l ∈ Finset.range (ν + 1),
        (Nat.choose ν l : ℚ) * (((q : ℚ) + 1) * (a : ℚ)) ^ (ν - l) * (d : ℚ) ^ l *
          ∑ j ∈ Rblock, (j : ℚ) ^ l := by
    have hcon : ∑ j ∈ Rblock,
        ((((j - 1) / (k - 1) + 1 : ℕ) : ℚ) * (a : ℚ) + (j : ℚ) * (d : ℚ)) ^ ν =
        ∑ j ∈ Rblock, (((q + 1 : ℕ) : ℚ) * (a : ℚ) + (j : ℚ) * (d : ℚ)) ^ ν := by
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [hval_R j hj]
    have hcomm : ∀ j : ℕ, ((((q + 1 : ℕ) : ℚ) * (a : ℚ) + (j : ℚ) * (d : ℚ)) ^ ν) =
        (((j : ℚ) * (d : ℚ) + ((q + 1 : ℕ) : ℚ) * (a : ℚ)) ^ ν) := fun j => by rw [add_comm]
    rw [hcon]
    simp_rw [hcomm, add_pow]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    push_cast
    ring
  rw [hsum_S, hsum_R, Finset.sum_comm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  have hl1 : ((l : ℚ) + 1) ≠ 0 := by positivity
  have hR_le : q * (k - 1) + 1 ≤ (a - 1) + 1 := by
    have := Nat.div_mul_le_self (a - 1) (k - 1)
    dsimp only [q]
    omega
  have ha_eq : ((a - 1 + 1 : ℕ) : ℚ) = (a : ℚ) := by
    rw [show a - 1 + 1 = a by omega]
  have hS_bern : ∀ s ∈ Finset.Icc 1 q,
      ∑ j ∈ Sblock s, (j : ℚ) ^ l =
        (1 / ((l : ℚ) + 1)) * ∑ r ∈ Finset.range (l + 1),
          (Nat.choose (l + 1) r : ℚ) * bernoulli r *
            (((s * (k - 1) + 1 : ℕ) : ℚ) ^ (l + 1 - r) - (((s - 1) * (k - 1) + 1 : ℕ) : ℚ) ^ (l + 1 - r)) := by
    intro s hs
    simp only [Finset.mem_Icc] at hs
    have hle : (s - 1) * (k - 1) + 1 ≤ s * (k - 1) + 1 := by
      have : (s - 1) * (k - 1) ≤ s * (k - 1) := Nat.mul_le_mul_right _ (by omega)
      omega
    have hb := sum_Icc_pow_eq_bernoulli ((s - 1) * (k - 1) + 1) (s * (k - 1)) l hle
    dsimp only [Sblock]
    rw [← hb]
    field_simp [hl1]
  have hR_bern : ∑ j ∈ Rblock, (j : ℚ) ^ l =
      (1 / ((l : ℚ) + 1)) * ∑ r ∈ Finset.range (l + 1),
        (Nat.choose (l + 1) r : ℚ) * bernoulli r *
          ((a : ℚ) ^ (l + 1 - r) - ((q * (k - 1) + 1 : ℕ) : ℚ) ^ (l + 1 - r)) := by
    have hb := sum_Icc_pow_eq_bernoulli (q * (k - 1) + 1) (a - 1) l hR_le
    rw [ha_eq] at hb
    dsimp only [Rblock]
    rw [← hb]
    field_simp [hl1]
  have hS_rew : (∑ s ∈ Finset.Icc 1 q,
      (Nat.choose ν l : ℚ) * ((s : ℚ) * (a : ℚ)) ^ (ν - l) * (d : ℚ) ^ l * ∑ j ∈ Sblock s, (j : ℚ) ^ l) +
      (Nat.choose ν l : ℚ) * (((q : ℚ) + 1) * (a : ℚ)) ^ (ν - l) * (d : ℚ) ^ l * ∑ j ∈ Rblock, (j : ℚ) ^ l =
      ∑ r ∈ Finset.range (l + 1),
        (Nat.choose ν l : ℚ) * (Nat.choose (l + 1) r : ℚ) *
          ((bernoulli r * (a : ℚ) ^ (ν - l) * (d : ℚ) ^ l) / ((l : ℚ) + 1)) *
          ((∑ s ∈ Finset.Icc 1 q, (s : ℚ) ^ (ν - l) *
            (((s * (k - 1) + 1 : ℕ) : ℚ) ^ (l + 1 - r) - (((s - 1) * (k - 1) + 1 : ℕ) : ℚ) ^ (l + 1 - r))) +
            ((q : ℚ) + 1) ^ (ν - l) * ((a : ℚ) ^ (l + 1 - r) - ((q * (k - 1) + 1 : ℕ) : ℚ) ^ (l + 1 - r))) := by
    have hcon_S : ∑ s ∈ Finset.Icc 1 q,
        (Nat.choose ν l : ℚ) * ((s : ℚ) * (a : ℚ)) ^ (ν - l) * (d : ℚ) ^ l * ∑ j ∈ Sblock s, (j : ℚ) ^ l =
        ∑ s ∈ Finset.Icc 1 q, ∑ r ∈ Finset.range (l + 1),
          (Nat.choose ν l : ℚ) * (Nat.choose (l + 1) r : ℚ) *
            ((bernoulli r * (a : ℚ) ^ (ν - l) * (d : ℚ) ^ l) / ((l : ℚ) + 1)) *
            ((s : ℚ) ^ (ν - l) *
              (((s * (k - 1) + 1 : ℕ) : ℚ) ^ (l + 1 - r) - (((s - 1) * (k - 1) + 1 : ℕ) : ℚ) ^ (l + 1 - r))) := by
      refine Finset.sum_congr rfl fun s hs => ?_
      rw [hS_bern s hs, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [mul_pow]
      ring
    rw [hcon_S, hR_bern, Finset.sum_comm, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [mul_pow, ← Finset.mul_sum]
    ring
  rw [hS_rew]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [sum_by_parts_geom q (ν - l) (l + 1 - r) k (a : ℚ)]

theorem prove_claim_3 : claim_3 := by
  intro a d k μ ha hd hgcd hk2 hka q
  have hne := arithSeq_ne_nil hk2 (a := a) (d := d)
  have hpos := arithSeq_pos ha (d := d) (k := k)
  have hle := arithSeq_head_le hk2 (a := a) (d := d)
  have hgcd' := arithSeq_gcd hgcd hk2
  have hmres := tableM_isMinRes ha hd hgcd hk2 hka
  have hc2 := prove_claim_2 (arithSeq a d k) (tableM a d k) μ hne hpos hle hgcd' hmres
  rw [arithSeq_head! hk2] at hc2
  rw [hc2]
  have ha_ne : (a : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt ha
  congr 1
  congr 1
  refine Finset.sum_congr rfl fun kap hkap => ?_
  have hkap_le : kap ≤ μ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hkap)
  have hsum := sum_tableM_pow ha hd hgcd hk2 hka (μ + 1 - kap)
  dsimp only at hsum
  rw [hsum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l hl => ?_
  have hl_le : l ≤ μ + 1 - kap := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hz : (a : ℚ) ^ ((kap : ℤ) - 1) * (a : ℚ) ^ (μ + 1 - kap - l) = (a : ℚ) ^ ((μ : ℤ) - (l : ℤ)) := by
    rw [← zpow_natCast (a : ℚ) (μ + 1 - kap - l), ← zpow_add₀ ha_ne]
    congr 1
    omega
  calc (Nat.choose (μ + 1) kap : ℚ) * bernoulli kap * (a : ℚ) ^ ((kap : ℤ) - 1) *
        ((Nat.choose (μ + 1 - kap) l : ℚ) * (Nat.choose (l + 1) j : ℚ) *
          (bernoulli j * (a : ℚ) ^ (μ + 1 - kap - l) * (d : ℚ) ^ l / ((l : ℚ) + 1)) *
          ((((q : ℚ) + 1) ^ (μ + 1 - kap - l) * (a : ℚ) ^ (l + 1 - j) - 1) -
            ∑ i ∈ Finset.Icc 1 q,
              (((i : ℚ) + 1) ^ (μ + 1 - kap - l) - (i : ℚ) ^ (μ + 1 - kap - l)) *
                (((i * (k - 1) + 1 : ℕ) : ℚ) ^ (l + 1 - j))))
      = (Nat.choose (μ + 1) kap : ℚ) * (Nat.choose (μ + 1 - kap) l : ℚ) *
          (Nat.choose (l + 1) j : ℚ) *
          ((bernoulli kap * bernoulli j * ((a : ℚ) ^ ((kap : ℤ) - 1) * (a : ℚ) ^ (μ + 1 - kap - l)) * (d : ℚ) ^ l) / ((l : ℚ) + 1)) *
          ((((q : ℚ) + 1) ^ (μ + 1 - kap - l) * (a : ℚ) ^ (l + 1 - j) - 1) -
            ∑ i ∈ Finset.Icc 1 q,
              (((i : ℚ) + 1) ^ (μ + 1 - kap - l) - (i : ℚ) ^ (μ + 1 - kap - l)) *
                (((i * (k - 1) + 1 : ℕ) : ℚ) ^ (l + 1 - j))) := by ring
    _ = _ := by rw [hz]

private lemma sum_t_pow_eq_bern_diff (i q_i a1 μ : ℕ) (ha1 : 0 < a1) :
    ((μ : ℚ) + 1) * ∑ t ∈ Finset.range q_i, ((i + t * a1 : ℕ) : ℚ) ^ μ =
      ∑ n ∈ Finset.range (μ + 1),
        (Nat.choose (μ + 1) n : ℚ) * bernoulli n * (a1 : ℚ) ^ ((n : ℤ) - 1) *
          ((((i + q_i * a1 : ℕ) : ℚ) ^ (μ + 1 - n)) - (i : ℚ) ^ (μ + 1 - n)) := by
  have ha1_ne : (a1 : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt ha1
  have hind : ∀ q : ℕ,
      ((μ : ℚ) + 1) * ∑ t ∈ Finset.range q, ((i + t * a1 : ℕ) : ℚ) ^ μ =
        (a1 : ℚ) ^ μ *
          ((Polynomial.bernoulli (μ + 1)).eval ((q : ℚ) + (i : ℚ) / (a1 : ℚ)) -
            (Polynomial.bernoulli (μ + 1)).eval ((i : ℚ) / (a1 : ℚ))) := by
    intro q
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      have hstep := Polynomial.bernoulli_eval_one_add (μ + 1) ((q : ℚ) + (i : ℚ) / (a1 : ℚ))
      rw [show (1 : ℚ) + ((q : ℚ) + (i : ℚ) / (a1 : ℚ)) = ((q + 1 : ℕ) : ℚ) + (i : ℚ) / (a1 : ℚ) by
        push_cast; ring] at hstep
      have hpow : (a1 : ℚ) ^ μ * ((q : ℚ) + (i : ℚ) / (a1 : ℚ)) ^ μ =
          ((i + q * a1 : ℕ) : ℚ) ^ μ := by
        rw [← mul_pow]
        congr 1
        push_cast
        field_simp [ha1_ne]
        ring
      rw [hstep]
      simp only [Nat.add_sub_cancel] at hstep ⊢
      push_cast at hpow ⊢
      rw [show (a1 : ℚ) ^ μ * ((Polynomial.bernoulli (μ + 1)).eval ((q : ℚ) + (i : ℚ) / (a1 : ℚ)) +
            ((μ : ℚ) + 1) * ((q : ℚ) + (i : ℚ) / (a1 : ℚ)) ^ μ -
            (Polynomial.bernoulli (μ + 1)).eval ((i : ℚ) / (a1 : ℚ))) =
          (a1 : ℚ) ^ μ * ((Polynomial.bernoulli (μ + 1)).eval ((q : ℚ) + (i : ℚ) / (a1 : ℚ)) -
            (Polynomial.bernoulli (μ + 1)).eval ((i : ℚ) / (a1 : ℚ))) +
          ((μ : ℚ) + 1) * ((a1 : ℚ) ^ μ * ((q : ℚ) + (i : ℚ) / (a1 : ℚ)) ^ μ) by ring, hpow]
  have hev : ∀ x : ℕ,
      (a1 : ℚ) ^ μ * (Polynomial.bernoulli (μ + 1)).eval ((x : ℚ) / (a1 : ℚ)) =
        ∑ n ∈ Finset.range (μ + 1),
          (Nat.choose (μ + 1) n : ℚ) * bernoulli n * (a1 : ℚ) ^ ((n : ℤ) - 1) *
            (x : ℚ) ^ (μ + 1 - n) +
          (a1 : ℚ) ^ μ * bernoulli (μ + 1) := by
    intro x
    rw [Polynomial.bernoulli_def, Polynomial.eval_finsetSum]
    simp only [Polynomial.eval_monomial]
    rw [← Finset.sum_range_reflect _ (μ + 2), Finset.sum_range_succ, mul_add]
    simp only [show μ + 2 - 1 - (μ + 1) = 0 by omega, Nat.sub_zero,
      pow_zero, mul_one, Nat.choose_zero_right, Nat.choose_self,
      Nat.cast_one, one_mul, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn_le : n ≤ μ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
    rw [show μ + 1 - (μ + 2 - 1 - n) = n by omega,
      show μ + 2 - 1 - n = μ + 1 - n by omega, Nat.choose_symm (by omega : n ≤ μ + 1), div_pow]
    have hz : (a1 : ℚ) ^ μ / (a1 : ℚ) ^ (μ + 1 - n) = (a1 : ℚ) ^ ((n : ℤ) - 1) := by
      rw [← zpow_natCast (a1 : ℚ) μ, ← zpow_natCast (a1 : ℚ) (μ + 1 - n), ← zpow_sub₀ ha1_ne]
      congr 1
      omega
    rw [← hz]
    ring
  have hqi_eq : (q_i : ℚ) + (i : ℚ) / (a1 : ℚ) = ((i + q_i * a1 : ℕ) : ℚ) / (a1 : ℚ) := by
    push_cast
    field_simp [ha1_ne]
    ring
  rw [hind q_i, hqi_eq, mul_sub, hev (i + q_i * a1), hev i, add_sub_add_right_eq_sub,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun n _ => ?_
  ring

private lemma chu_vandermonde_choose (A B N : ℕ) :
    ∑ t ∈ Finset.range (N + 1),
      Nat.choose (A + (N - t)) (N - t) * Nat.choose (B + t) t =
      Nat.choose (A + B + 1 + N) N := by
  induction A generalizing N with
  | zero =>
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ]
      simp only [zero_add, Nat.choose_self, one_mul] at ih ⊢
      rw [ih, show B + 1 + (N + 1) = (B + N + 1) + 1 by omega,
        show B + (N + 1) = B + N + 1 by omega,
        show B + 1 + N = B + N + 1 by omega]
      exact (Nat.choose_succ_succ (B + N + 1) N).symm
  | succ A ihA =>
    induction N with
    | zero => simp
    | succ N ihN =>
      rw [Finset.sum_range_succ]
      have hsplit : ∑ t ∈ Finset.range (N + 1),
          Nat.choose (A + 1 + (N + 1 - t)) (N + 1 - t) * Nat.choose (B + t) t =
          (∑ t ∈ Finset.range (N + 1),
            Nat.choose (A + (N + 1 - t)) (N + 1 - t) * Nat.choose (B + t) t) +
          ∑ t ∈ Finset.range (N + 1),
            Nat.choose (A + 1 + (N - t)) (N - t) * Nat.choose (B + t) t := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun t ht => ?_
        have htn : t ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
        have h1 : N + 1 - t = (N - t) + 1 := by omega
        have h2 : A + 1 + (N + 1 - t) = (A + (N - t) + 1) + 1 := by omega
        have h3 : A + (N - t + 1) = A + (N - t) + 1 := by omega
        have h4 : A + 1 + (N - t) = A + (N - t) + 1 := by omega
        rw [h2, h1, Nat.choose_succ_succ, h3, h4]
        ring
      rw [hsplit]
      have htail : Nat.choose (A + 1 + (N + 1 - (N + 1))) (N + 1 - (N + 1)) * Nat.choose (B + (N + 1)) (N + 1) =
          Nat.choose (A + (N + 1 - (N + 1))) (N + 1 - (N + 1)) * Nat.choose (B + (N + 1)) (N + 1) := by
        simp
      rw [htail]
      have hre : (∑ t ∈ Finset.range (N + 1),
          Nat.choose (A + (N + 1 - t)) (N + 1 - t) * Nat.choose (B + t) t) +
          Nat.choose (A + (N + 1 - (N + 1))) (N + 1 - (N + 1)) * Nat.choose (B + (N + 1)) (N + 1) =
          Nat.choose (A + B + 1 + (N + 1)) (N + 1) := by
        rw [← Finset.sum_range_succ]
        exact ihA (N + 1)
      calc (∑ t ∈ Finset.range (N + 1),
              Nat.choose (A + (N + 1 - t)) (N + 1 - t) * Nat.choose (B + t) t) +
            (∑ t ∈ Finset.range (N + 1),
              Nat.choose (A + 1 + (N - t)) (N - t) * Nat.choose (B + t) t) +
            Nat.choose (A + (N + 1 - (N + 1))) (N + 1 - (N + 1)) * Nat.choose (B + (N + 1)) (N + 1)
          = ((∑ t ∈ Finset.range (N + 1),
                Nat.choose (A + (N + 1 - t)) (N + 1 - t) * Nat.choose (B + t) t) +
              Nat.choose (A + (N + 1 - (N + 1))) (N + 1 - (N + 1)) * Nat.choose (B + (N + 1)) (N + 1)) +
            ∑ t ∈ Finset.range (N + 1),
              Nat.choose (A + 1 + (N - t)) (N - t) * Nat.choose (B + t) t := by ring
        _ = Nat.choose (A + B + 1 + (N + 1)) (N + 1) + Nat.choose (A + 1 + B + 1 + N) N := by
            rw [hre, ihN]
        _ = Nat.choose (A + 1 + B + 1 + (N + 1)) (N + 1) := by
            have he1 : A + B + 1 + (N + 1) = A + 1 + B + 1 + N := by omega
            have he2 : A + 1 + B + 1 + (N + 1) = (A + 1 + B + 1 + N) + 1 := by omega
            rw [he1, he2, add_comm (Nat.choose _ (N + 1))]
            exact (Nat.choose_succ_succ (A + 1 + B + 1 + N) N).symm

private lemma finite_diff_pow_zero (d m : ℕ) (hdm : d < m) (x : ℂ) :
    ∑ k ∈ Finset.range (m + 1), (-1 : ℂ) ^ k * (Nat.choose m k : ℂ) * (x - (k : ℂ)) ^ d = 0 := by
  induction m generalizing d x with
  | zero => omega
  | succ m ih =>
    have hstep : ∑ k ∈ Finset.range (m + 2), (-1 : ℂ) ^ k * (Nat.choose (m + 1) k : ℂ) * (x - (k : ℂ)) ^ d =
        ∑ k ∈ Finset.range (m + 1),
          (-1 : ℂ) ^ k * (Nat.choose m k : ℂ) * ((x - (k : ℂ)) ^ d - (x - ((k + 1 : ℕ) : ℂ)) ^ d) := by
      have hdecomp : ∀ k ∈ Finset.range (m + 2),
          (-1 : ℂ) ^ k * (Nat.choose (m + 1) k : ℂ) * (x - (k : ℂ)) ^ d =
            (if k ≤ m then (-1 : ℂ) ^ k * (Nat.choose m k : ℂ) * (x - (k : ℂ)) ^ d else 0) +
            (if 1 ≤ k then (-1 : ℂ) ^ k * (Nat.choose m (k - 1) : ℂ) * (x - (k : ℂ)) ^ d else 0) := by
        intro k hk
        have hkm : k ≤ m + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        by_cases hk0 : k = 0
        · subst hk0; simp
        · by_cases hkmax : k = m + 1
          · subst hkmax
            simp [Nat.not_succ_le_self]
          · have hk1 : 1 ≤ k := by omega
            have hkl : k ≤ m := by omega
            simp only [hkl, hk1, ↓reduceIte]
            have hch : Nat.choose (m + 1) k = Nat.choose m k + Nat.choose m (k - 1) := by
              rw [show k = (k - 1) + 1 by omega]
              simpa [add_comm] using Nat.choose_succ_succ m (k - 1)
            rw [hch]
            push_cast
            ring
      rw [Finset.sum_congr rfl hdecomp, Finset.sum_add_distrib]
      have h1 : ∑ k ∈ Finset.range (m + 2),
          (if k ≤ m then (-1 : ℂ) ^ k * (Nat.choose m k : ℂ) * (x - (k : ℂ)) ^ d else 0) =
          ∑ k ∈ Finset.range (m + 1), (-1 : ℂ) ^ k * (Nat.choose m k : ℂ) * (x - (k : ℂ)) ^ d := by
        rw [Finset.sum_range_succ]
        simp [Nat.not_succ_le_self]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hkl : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        simp [hkl]
      have h2 : ∑ k ∈ Finset.range (m + 2),
          (if 1 ≤ k then (-1 : ℂ) ^ k * (Nat.choose m (k - 1) : ℂ) * (x - (k : ℂ)) ^ d else 0) =
          ∑ k ∈ Finset.range (m + 1), -((-1 : ℂ) ^ k * (Nat.choose m k : ℂ) * (x - ((k + 1 : ℕ) : ℂ)) ^ d) := by
        rw [Finset.sum_range_succ']
        simp only [nonpos_iff_eq_zero, one_ne_zero, ↓reduceIte, add_zero]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [Nat.le_add_left, ↓reduceIte, Nat.add_sub_cancel, pow_succ]
        ring
      rw [h1, h2, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [hstep]
    by_cases hd0 : d = 0
    · subst hd0
      simp
    · have hsub : ∀ k : ℕ, (x - (k : ℂ)) ^ d - (x - ((k + 1 : ℕ) : ℂ)) ^ d =
          - ∑ j ∈ Finset.range d, (Nat.choose d j : ℂ) * (-1 : ℂ) ^ (d - j) * (x - (k : ℂ)) ^ j := by
        intro k
        have heq : (x - ((k + 1 : ℕ) : ℂ)) = (x - (k : ℂ)) + (-1 : ℂ) := by
          push_cast; ring
        rw [heq, add_pow, Finset.sum_range_succ]
        simp only [Nat.sub_self, pow_zero, mul_one, Nat.choose_self, Nat.cast_one, one_mul]
        have hcomm : ∑ j ∈ Finset.range d, (x - (k : ℂ)) ^ j * (-1 : ℂ) ^ (d - j) * (Nat.choose d j : ℂ) =
            ∑ j ∈ Finset.range d, (Nat.choose d j : ℂ) * (-1 : ℂ) ^ (d - j) * (x - (k : ℂ)) ^ j := by
          refine Finset.sum_congr rfl fun j _ => by ring
        rw [hcomm]
        ring
      simp_rw [hsub, mul_neg, Finset.mul_sum, Finset.sum_neg_distrib]
      rw [Finset.sum_comm]
      have hz : ∑ j ∈ Finset.range d, ∑ k ∈ Finset.range (m + 1),
          (-1 : ℂ) ^ k * (Nat.choose m k : ℂ) * ((Nat.choose d j : ℂ) * (-1 : ℂ) ^ (d - j) * (x - (k : ℂ)) ^ j) = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        have hjd : j < d := Finset.mem_range.mp hj
        have hrw : ∑ k ∈ Finset.range (m + 1),
            (-1 : ℂ) ^ k * (Nat.choose m k : ℂ) * ((Nat.choose d j : ℂ) * (-1 : ℂ) ^ (d - j) * (x - (k : ℂ)) ^ j) =
            ((Nat.choose d j : ℂ) * (-1 : ℂ) ^ (d - j)) *
              ∑ k ∈ Finset.range (m + 1), (-1 : ℂ) ^ k * (Nat.choose m k : ℂ) * (x - (k : ℂ)) ^ j := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => by ring
        rw [hrw, ih j (by omega) x, mul_zero]
      rw [hz, neg_zero]

private lemma eulerian_reflect_sum (s j : ℕ) (hjs : j ≤ s) :
    (-1 : ℂ) ^ s * (eulerian s (s - j) : ℂ) =
      (-1 : ℂ) ^ (s - j) * ∑ t ∈ Finset.range (j + 1),
        (-1 : ℂ) ^ t * (Nat.choose (s + 1) (j - t) : ℂ) * (t : ℂ) ^ s := by
  have hfd := finite_diff_pow_zero s (s + 1) (Nat.lt_succ_self s) ((s - j + 1 : ℕ) : ℂ)
  rw [show s + 1 + 1 = (s - j + 1) + (j + 1) by omega, Finset.sum_range_add] at hfd
  have hp1 : ∑ k ∈ Finset.range (s - j + 1),
      (-1 : ℂ) ^ k * (Nat.choose (s + 1) k : ℂ) * (((s - j + 1 : ℕ) : ℂ) - (k : ℂ)) ^ s =
      (eulerian s (s - j) : ℂ) := by
    unfold eulerian
    push_cast
    refine Finset.sum_congr rfl fun k hk => ?_
    have hks : k ≤ s - j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    congr 1
    have hcast : ((s - j : ℕ) : ℂ) + 1 - (k : ℂ) = ((s - j - k : ℕ) : ℂ) + 1 := by
      rw [← Nat.cast_add_one, ← Nat.cast_add_one, ← Nat.cast_sub (by omega)]
      congr 1
      omega
    rw [hcast]
  have hp2 : ∑ t ∈ Finset.range (j + 1),
      (-1 : ℂ) ^ ((s - j + 1) + t) * (Nat.choose (s + 1) ((s - j + 1) + t) : ℂ) *
        (((s - j + 1 : ℕ) : ℂ) - (((s - j + 1) + t : ℕ) : ℂ)) ^ s =
      - (-1 : ℂ) ^ s * (-1 : ℂ) ^ (s - j) * ∑ t ∈ Finset.range (j + 1),
        (-1 : ℂ) ^ t * (Nat.choose (s + 1) (j - t) : ℂ) * (t : ℂ) ^ s := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t ht => ?_
    have htj : t ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
    have hch : Nat.choose (s + 1) ((s - j + 1) + t) = Nat.choose (s + 1) (j - t) := by
      rw [← Nat.choose_symm (by omega : (s - j + 1) + t ≤ s + 1)]
      congr 1
      omega
    have hsub : ((s - j + 1 : ℕ) : ℂ) - (((s - j + 1) + t : ℕ) : ℂ) = -(t : ℂ) := by
      push_cast; ring
    rw [hch, hsub, neg_pow, pow_add, pow_add]
    ring
  rw [hp1, hp2] at hfd
  have heq : (eulerian s (s - j) : ℂ) =
      (-1 : ℂ) ^ s * (-1 : ℂ) ^ (s - j) * ∑ t ∈ Finset.range (j + 1),
        (-1 : ℂ) ^ t * (Nat.choose (s + 1) (j - t) : ℂ) * (t : ℂ) ^ s := by
    linear_combination hfd
  have hsq : (-1 : ℂ) ^ s * (-1 : ℂ) ^ s = 1 := by rw [← pow_add, ← two_mul]; simp
  calc (-1 : ℂ) ^ s * (eulerian s (s - j) : ℂ)
      = ((-1 : ℂ) ^ s * (-1 : ℂ) ^ s) * (-1 : ℂ) ^ (s - j) *
          ∑ t ∈ Finset.range (j + 1), (-1 : ℂ) ^ t * (Nat.choose (s + 1) (j - t) : ℂ) * (t : ℂ) ^ s := by
        rw [heq]; ring
    _ = _ := by rw [hsq, one_mul]

private lemma chu_vandermonde_eulerian (s : ℕ) (x : ℂ) :
    ∑ r ∈ Finset.range (s + 1), (-1 : ℂ) ^ r * x ^ r * (x - 1) ^ (s - r) *
      ∑ k ∈ Finset.range (r + 1), (-1 : ℂ) ^ (r - k) * (Nat.choose r k : ℂ) * (k : ℂ) ^ s =
    (-1 : ℂ) ^ s * ∑ j ∈ Finset.range (s + 1), (eulerian s (s - j) : ℂ) * x ^ j := by
  let F : ℕ → ℕ → ℂ := fun r m =>
    (-1 : ℂ) ^ r * x ^ r * ((Nat.choose (s - r) m : ℂ) * x ^ m * (-1 : ℂ) ^ (s - r - m)) *
      ∑ k ∈ Finset.range (r + 1), (-1 : ℂ) ^ (r - k) * (Nat.choose r k : ℂ) * (k : ℂ) ^ s
  have hexp : ∑ r ∈ Finset.range (s + 1), (-1 : ℂ) ^ r * x ^ r * (x - 1) ^ (s - r) *
      ∑ k ∈ Finset.range (r + 1), (-1 : ℂ) ^ (r - k) * (Nat.choose r k : ℂ) * (k : ℂ) ^ s =
      ∑ r ∈ Finset.range (s + 1), ∑ m ∈ Finset.range (s - r + 1), F r m := by
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [sub_eq_add_neg, add_pow]
    conv_lhs => arg 1; rw [Finset.mul_sum]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ => ?_
    dsimp only [F]
    ring
  rw [hexp]
  have hreidx : ∑ r ∈ Finset.range (s + 1), ∑ m ∈ Finset.range (s - r + 1), F r m =
      ∑ j ∈ Finset.range (s + 1), ∑ r ∈ Finset.range (j + 1), F r (j - r) := by
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_nbij' (fun p => ⟨p.1 + p.2, p.1⟩) (fun q => ⟨q.2, q.1 - q.2⟩) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨r, m⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_range] at hp ⊢
      omega
    · rintro ⟨j, r⟩ hq
      simp only [Finset.mem_sigma, Finset.mem_range] at hq ⊢
      omega
    · rintro ⟨r, m⟩ _
      dsimp
      rw [Nat.add_sub_cancel_left]
    · rintro ⟨j, r⟩ hq
      simp only [Finset.mem_sigma, Finset.mem_range] at hq
      dsimp
      rw [Nat.add_sub_of_le (by omega)]
    · rintro ⟨r, m⟩ _
      dsimp
      rw [Nat.add_sub_cancel_left]
  rw [hreidx, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjs : j ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hj_eq : ∑ r ∈ Finset.range (j + 1), F r (j - r) =
      (∑ r ∈ Finset.range (j + 1), ∑ k ∈ Finset.range (j + 1),
        if k ≤ r then
          (-1 : ℂ) ^ (s - j) * (-1 : ℂ) ^ k * (k : ℂ) ^ s *
            ((Nat.choose (s - r) (j - r) : ℂ) * (Nat.choose r k : ℂ))
        else 0) * x ^ j := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hrj : r ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    rw [Finset.sum_mul]
    dsimp only [F]
    have hsplit_k : (∑ k ∈ Finset.range (j + 1),
        (if k ≤ r then (-1 : ℂ) ^ (s - j) * (-1 : ℂ) ^ k * (k : ℂ) ^ s *
          ((Nat.choose (s - r) (j - r) : ℂ) * (Nat.choose r k : ℂ)) else 0) * x ^ j) =
        ∑ k ∈ Finset.range (r + 1),
          ((-1 : ℂ) ^ (s - j) * (-1 : ℂ) ^ k * (k : ℂ) ^ s *
            ((Nat.choose (s - r) (j - r) : ℂ) * (Nat.choose r k : ℂ))) * x ^ j := by
      rw [← Finset.sum_mul, ← Finset.sum_filter]
      have hfil : (Finset.range (j + 1)).filter (fun k => k ≤ r) = Finset.range (r + 1) := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_range]
        omega
      rw [hfil, Finset.sum_mul]
    rw [hsplit_k, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkr : k ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hxp : x ^ r * x ^ (j - r) = x ^ j := by
      rw [← pow_add, show r + (j - r) = j by omega]
    have hmp : (-1 : ℂ) ^ r * (-1 : ℂ) ^ (r - k) = (-1 : ℂ) ^ k := by
      calc (-1 : ℂ) ^ r * (-1 : ℂ) ^ (r - k)
          = (-1 : ℂ) ^ (k + (r - k)) * (-1 : ℂ) ^ (r - k) := by rw [Nat.add_sub_cancel' hkr]
        _ = (-1 : ℂ) ^ k * ((-1 : ℂ) ^ (r - k) * (-1 : ℂ) ^ (r - k)) := by rw [pow_add]; ring
        _ = (-1 : ℂ) ^ k * (-1 : ℂ) ^ (2 * (r - k)) := by rw [← pow_add, two_mul]
        _ = (-1 : ℂ) ^ k := by simp
    have hms : s - r - (j - r) = s - j := by omega
    rw [hms]
    calc (-1 : ℂ) ^ r * x ^ r * ((Nat.choose (s - r) (j - r) : ℂ) * x ^ (j - r) * (-1 : ℂ) ^ (s - j)) *
          ((-1 : ℂ) ^ (r - k) * (Nat.choose r k : ℂ) * (k : ℂ) ^ s)
        = (-1 : ℂ) ^ (s - j) * ((-1 : ℂ) ^ r * (-1 : ℂ) ^ (r - k)) * (k : ℂ) ^ s *
            ((Nat.choose (s - r) (j - r) : ℂ) * (Nat.choose r k : ℂ)) * (x ^ r * x ^ (j - r)) := by ring
      _ = _ := by rw [hxp, hmp]
  rw [hj_eq, ← mul_assoc]
  congr 1
  rw [Finset.sum_comm]
  have hinner : ∀ k ∈ Finset.range (j + 1),
      (∑ r ∈ Finset.range (j + 1),
        if k ≤ r then (-1 : ℂ) ^ (s - j) * (-1 : ℂ) ^ k * (k : ℂ) ^ s *
          ((Nat.choose (s - r) (j - r) : ℂ) * (Nat.choose r k : ℂ))
        else 0) =
      (-1 : ℂ) ^ (s - j) * ((-1 : ℂ) ^ k * (Nat.choose (s + 1) (j - k) : ℂ) * (k : ℂ) ^ s) := by
    intro k hk
    have hkj : k ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [← Finset.sum_filter]
    have hfil : (Finset.range (j + 1)).filter (fun r => k ≤ r) = Finset.Icc k j := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
      omega
    rw [hfil]
    have hreidx_r : ∑ r ∈ Finset.Icc k j,
        (-1 : ℂ) ^ (s - j) * (-1 : ℂ) ^ k * (k : ℂ) ^ s *
          ((Nat.choose (s - r) (j - r) : ℂ) * (Nat.choose r k : ℂ)) =
        (-1 : ℂ) ^ (s - j) * (-1 : ℂ) ^ k * (k : ℂ) ^ s *
          ((∑ t ∈ Finset.range (j - k + 1),
            Nat.choose ((s - j) + (j - k - t)) (j - k - t) * Nat.choose (k + t) t : ℕ) : ℂ) := by
      push_cast
      rw [Finset.mul_sum]
      refine Finset.sum_nbij' (fun r => r - k) (fun t => k + t) ?_ ?_ ?_ ?_ ?_
      · intro r hr; simp only [Finset.mem_coe, Finset.mem_Icc, Finset.mem_range] at hr ⊢; omega
      · intro t ht; simp only [Finset.mem_coe, Finset.mem_range, Finset.mem_Icc] at ht ⊢; omega
      · intro r hr; simp only [Finset.mem_coe, Finset.mem_Icc] at hr; omega
      · intro t _; omega
      · intro r hr
        simp only [Finset.mem_coe, Finset.mem_Icc] at hr
        have h1 : s - j + (j - k - (r - k)) = s - r := by omega
        have h2 : j - k - (r - k) = j - r := by omega
        have h3 : k + (r - k) = r := by omega
        rw [h1, h2, ← Nat.choose_symm hr.1, h3]
    rw [hreidx_r, chu_vandermonde_choose (s - j) k (j - k)]
    have hsum_idx : (s - j) + k + 1 + (j - k) = s + 1 := by omega
    rw [hsum_idx]
    ring
  rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum]
  exact (eulerian_reflect_sum s j hjs).symm

private noncomputable def eulerPoly (n : ℕ) (x : ℂ) : ℂ :=
  ∑ j ∈ Finset.range (n + 1), (eulerian n (n - j) : ℂ) * x ^ j

private noncomputable def universalH (a μ : ℕ) (x y : ℂ) : ℂ :=
  ∑ n ∈ Finset.range (μ + 1),
    (((-(a : ℂ)) ^ n) / (x - 1) ^ (n + 1)) * (Nat.choose μ n : ℂ) * eulerPoly n x * y ^ (μ - n)

private lemma universalH_eq_diff (a μ : ℕ) {x : ℂ} (hx : x ≠ 1) (y : ℂ) :
    universalH a μ x y =
      ∑ r ∈ Finset.range (μ + 1), (-1 : ℂ) ^ r * (x ^ r / (x - 1) ^ (r + 1)) *
        ∑ k ∈ Finset.range (r + 1), (-1 : ℂ) ^ (r - k) * (Nat.choose r k : ℂ) * (y + (k : ℂ) * (a : ℂ)) ^ μ := by
  have hx1 : x - 1 ≠ 0 := sub_ne_zero.mpr hx
  have hexp : ∑ r ∈ Finset.range (μ + 1), (-1 : ℂ) ^ r * (x ^ r / (x - 1) ^ (r + 1)) *
      ∑ k ∈ Finset.range (r + 1), (-1 : ℂ) ^ (r - k) * (Nat.choose r k : ℂ) * (y + (k : ℂ) * (a : ℂ)) ^ μ =
      ∑ r ∈ Finset.range (μ + 1), ∑ n ∈ Finset.range (μ + 1),
        (-1 : ℂ) ^ r * (x ^ r / (x - 1) ^ (r + 1)) *
          ((Nat.choose μ n : ℂ) * y ^ (μ - n) * (a : ℂ) ^ n *
            ∑ k ∈ Finset.range (r + 1), (-1 : ℂ) ^ (r - k) * (Nat.choose r k : ℂ) * (k : ℂ) ^ n) := by
    refine Finset.sum_congr rfl fun r _ => ?_
    have hk_exp : ∑ k ∈ Finset.range (r + 1),
        (-1 : ℂ) ^ (r - k) * (Nat.choose r k : ℂ) * (y + (k : ℂ) * (a : ℂ)) ^ μ =
        ∑ n ∈ Finset.range (μ + 1),
          (Nat.choose μ n : ℂ) * y ^ (μ - n) * (a : ℂ) ^ n *
            ∑ k ∈ Finset.range (r + 1), (-1 : ℂ) ^ (r - k) * (Nat.choose r k : ℂ) * (k : ℂ) ^ n := by
      have hcomm_y : ∀ k : ℕ, (y + (k : ℂ) * (a : ℂ)) ^ μ = ((k : ℂ) * (a : ℂ) + y) ^ μ := fun k => by
        rw [add_comm]
      simp_rw [hcomm_y, add_pow, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun n _ => ?_
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [mul_pow]
      ring
    rw [hk_exp]
    simp_rw [Finset.mul_sum]
  rw [hexp, Finset.sum_comm]
  unfold universalH eulerPoly
  refine Finset.sum_congr rfl fun n hn => ?_
  have hn_le : n ≤ μ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
  have htrunc : ∀ r ∈ Finset.range (μ + 1), n < r →
      ∑ k ∈ Finset.range (r + 1), (-1 : ℂ) ^ (r - k) * (Nat.choose r k : ℂ) * (k : ℂ) ^ n = 0 := by
    intro r _ hnr
    have hfd := finite_diff_pow_zero n r hnr 0
    have hrw : ∑ k ∈ Finset.range (r + 1), (-1 : ℂ) ^ (r - k) * (Nat.choose r k : ℂ) * (k : ℂ) ^ n =
        (-1 : ℂ) ^ r * (-1 : ℂ) ^ n *
          ∑ k ∈ Finset.range (r + 1), (-1 : ℂ) ^ k * (Nat.choose r k : ℂ) * ((0 : ℂ) - (k : ℂ)) ^ n := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkr : k ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hsub : (0 : ℂ) - (k : ℂ) = -(k : ℂ) := by ring
      have hmp : (-1 : ℂ) ^ r * (-1 : ℂ) ^ k = (-1 : ℂ) ^ (r - k) := by
        calc (-1 : ℂ) ^ r * (-1 : ℂ) ^ k
            = (-1 : ℂ) ^ (k + (r - k)) * (-1 : ℂ) ^ k := by rw [Nat.add_sub_cancel' hkr]
          _ = (-1 : ℂ) ^ (r - k) * ((-1 : ℂ) ^ k * (-1 : ℂ) ^ k) := by rw [pow_add]; ring
          _ = (-1 : ℂ) ^ (r - k) * (-1 : ℂ) ^ (2 * k) := by rw [← pow_add, two_mul]
          _ = (-1 : ℂ) ^ (r - k) := by simp
      rw [hsub, neg_pow (k : ℂ) n]
      calc (-1 : ℂ) ^ (r - k) * (Nat.choose r k : ℂ) * (k : ℂ) ^ n
          = ((-1 : ℂ) ^ r * (-1 : ℂ) ^ k) * (Nat.choose r k : ℂ) * (((-1 : ℂ) ^ n * (-1 : ℂ) ^ n) * (k : ℂ) ^ n) := by
            rw [hmp, ← pow_add, ← two_mul, show (-1 : ℂ) ^ (2 * n) = 1 by simp [pow_mul], one_mul]
        _ = _ := by ring
    rw [hrw, hfd, mul_zero]
  have hcut : ∑ r ∈ Finset.range (μ + 1),
      (-1 : ℂ) ^ r * (x ^ r / (x - 1) ^ (r + 1)) *
        ((Nat.choose μ n : ℂ) * y ^ (μ - n) * (a : ℂ) ^ n *
          ∑ k ∈ Finset.range (r + 1), (-1 : ℂ) ^ (r - k) * (Nat.choose r k : ℂ) * (k : ℂ) ^ n) =
      ∑ r ∈ Finset.range (n + 1),
        (-1 : ℂ) ^ r * (x ^ r / (x - 1) ^ (r + 1)) *
          ((Nat.choose μ n : ℂ) * y ^ (μ - n) * (a : ℂ) ^ n *
            ∑ k ∈ Finset.range (r + 1), (-1 : ℂ) ^ (r - k) * (Nat.choose r k : ℂ) * (k : ℂ) ^ n) := by
    rw [show μ + 1 = (n + 1) + (μ - n) by omega, Finset.sum_range_add]
    have hz : ∑ t ∈ Finset.range (μ - n),
        (-1 : ℂ) ^ ((n + 1) + t) * (x ^ ((n + 1) + t) / (x - 1) ^ (((n + 1) + t) + 1)) *
          ((Nat.choose μ n : ℂ) * y ^ (μ - n) * (a : ℂ) ^ n *
            ∑ k ∈ Finset.range (((n + 1) + t) + 1),
              (-1 : ℂ) ^ (((n + 1) + t) - k) * (Nat.choose ((n + 1) + t) k : ℂ) * (k : ℂ) ^ n) = 0 := by
      refine Finset.sum_eq_zero fun t ht => ?_
      have hmem : (n + 1) + t ∈ Finset.range (μ + 1) := by
        rw [Finset.mem_range] at ht ⊢; omega
      rw [htrunc ((n + 1) + t) hmem (by omega), mul_zero, mul_zero]
    rw [hz, add_zero]
  rw [hcut]
  have heul := chu_vandermonde_eulerian n x
  have hfac : ∑ r ∈ Finset.range (n + 1),
      (-1 : ℂ) ^ r * (x ^ r / (x - 1) ^ (r + 1)) *
        ((Nat.choose μ n : ℂ) * y ^ (μ - n) * (a : ℂ) ^ n *
          ∑ k ∈ Finset.range (r + 1), (-1 : ℂ) ^ (r - k) * (Nat.choose r k : ℂ) * (k : ℂ) ^ n) =
      ((Nat.choose μ n : ℂ) * y ^ (μ - n) * (a : ℂ) ^ n / (x - 1) ^ (n + 1)) *
        ∑ r ∈ Finset.range (n + 1), (-1 : ℂ) ^ r * x ^ r * (x - 1) ^ (n - r) *
          ∑ k ∈ Finset.range (r + 1), (-1 : ℂ) ^ (r - k) * (Nat.choose r k : ℂ) * (k : ℂ) ^ n := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hrn : r ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    have hpow : (x - 1) ^ (n + 1) = (x - 1) ^ (r + 1) * (x - 1) ^ (n - r) := by
      rw [← pow_add, show r + 1 + (n - r) = n + 1 by omega]
    rw [hpow]
    have h1 : (x - 1) ^ (r + 1) ≠ 0 := pow_ne_zero _ hx1
    have h2 : (x - 1) ^ (n - r) ≠ 0 := pow_ne_zero _ hx1
    field_simp [h1, h2]
  rw [hfac, heul]
  rw [neg_pow]
  ring

private lemma universalH_step (a μ : ℕ) {x : ℂ} (hx : x ≠ 1) (y : ℂ) :
    x * universalH a μ x (y + (a : ℂ)) - universalH a μ x y = y ^ μ := by
  have hx1 : x - 1 ≠ 0 := sub_ne_zero.mpr hx
  rw [universalH_eq_diff a μ hx, universalH_eq_diff a μ hx]
  let D : ℕ → ℂ → ℂ := fun r z =>
    ∑ k ∈ Finset.range (r + 1), (-1 : ℂ) ^ (r - k) * (Nat.choose r k : ℂ) * (z + (k : ℂ) * (a : ℂ)) ^ μ
  have hD_step : ∀ r : ℕ, D r (y + (a : ℂ)) = D r y + D (r + 1) y := by
    intro r
    have hshift : D r (y + (a : ℂ)) =
        ∑ k ∈ Finset.range (r + 1), (-1 : ℂ) ^ (r - k) * (Nat.choose r k : ℂ) * (y + ((k + 1 : ℕ) : ℂ) * (a : ℂ)) ^ μ := by
      refine Finset.sum_congr rfl fun k _ => ?_
      congr 1
      push_cast
      ring
    rw [hshift]
    have hDr1 : D (r + 1) y =
        ∑ k ∈ Finset.range (r + 2),
          (-1 : ℂ) ^ (r + 1 - k) * (Nat.choose (r + 1) k : ℂ) * (y + (k : ℂ) * (a : ℂ)) ^ μ := rfl
    have hsplit : ∑ k ∈ Finset.range (r + 2),
        (-1 : ℂ) ^ (r + 1 - k) * (Nat.choose (r + 1) k : ℂ) * (y + (k : ℂ) * (a : ℂ)) ^ μ =
        (∑ k ∈ Finset.range (r + 1),
          (-1 : ℂ) ^ (r - k) * (Nat.choose r k : ℂ) * (y + ((k + 1 : ℕ) : ℂ) * (a : ℂ)) ^ μ) -
        ∑ k ∈ Finset.range (r + 1),
          (-1 : ℂ) ^ (r - k) * (Nat.choose r k : ℂ) * (y + (k : ℂ) * (a : ℂ)) ^ μ := by
      have hdec : ∀ k ∈ Finset.range (r + 2),
          (-1 : ℂ) ^ (r + 1 - k) * (Nat.choose (r + 1) k : ℂ) * (y + (k : ℂ) * (a : ℂ)) ^ μ =
          (if 1 ≤ k then (-1 : ℂ) ^ (r + 1 - k) * (Nat.choose r (k - 1) : ℂ) * (y + (k : ℂ) * (a : ℂ)) ^ μ else 0) +
          (if k ≤ r then (-1 : ℂ) ^ (r + 1 - k) * (Nat.choose r k : ℂ) * (y + (k : ℂ) * (a : ℂ)) ^ μ else 0) := by
        intro k hk
        have hkr : k ≤ r + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        by_cases hk0 : k = 0
        · subst hk0; simp
        · by_cases hkm : k = r + 1
          · subst hkm; simp
          · have hk1 : 1 ≤ k := by omega
            have hkl : k ≤ r := by omega
            simp only [hk1, hkl, ↓reduceIte]
            have hch : Nat.choose (r + 1) k = Nat.choose r (k - 1) + Nat.choose r k := by
              rw [show k = (k - 1) + 1 by omega]
              exact Nat.choose_succ_succ r (k - 1)
            rw [hch]; push_cast; ring
      rw [Finset.sum_congr rfl hdec, Finset.sum_add_distrib]
      have ha_sum : ∑ k ∈ Finset.range (r + 2),
          (if 1 ≤ k then (-1 : ℂ) ^ (r + 1 - k) * (Nat.choose r (k - 1) : ℂ) * (y + (k : ℂ) * (a : ℂ)) ^ μ else 0) =
          ∑ k ∈ Finset.range (r + 1),
            (-1 : ℂ) ^ (r - k) * (Nat.choose r k : ℂ) * (y + ((k + 1 : ℕ) : ℂ) * (a : ℂ)) ^ μ := by
        rw [Finset.sum_range_succ']
        simp only [nonpos_iff_eq_zero, one_ne_zero, ↓reduceIte, add_zero]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hexp_idx : r + 1 - (k + 1) = r - k := by omega
        simp only [Nat.le_add_left, ↓reduceIte, Nat.add_sub_cancel]
        rw [hexp_idx]
      have hb_sum : ∑ k ∈ Finset.range (r + 2),
          (if k ≤ r then (-1 : ℂ) ^ (r + 1 - k) * (Nat.choose r k : ℂ) * (y + (k : ℂ) * (a : ℂ)) ^ μ else 0) =
          - ∑ k ∈ Finset.range (r + 1),
            (-1 : ℂ) ^ (r - k) * (Nat.choose r k : ℂ) * (y + (k : ℂ) * (a : ℂ)) ^ μ := by
        rw [Finset.sum_range_succ, if_neg (Nat.not_succ_le_self r), add_zero, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hkl : k ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        simp only [hkl, ↓reduceIte]
        rw [show r + 1 - k = (r - k) + 1 by omega, pow_succ]
        ring
      rw [ha_sum, hb_sum]; ring
    rw [hDr1, hsplit]
    dsimp only [D]
    ring
  have hD_top : D (μ + 1) y = 0 := by
    dsimp only [D]
    have hcomm_y : ∀ k : ℕ, (y + (k : ℂ) * (a : ℂ)) ^ μ = ((k : ℂ) * (a : ℂ) + y) ^ μ := fun k => by
      rw [add_comm]
    simp_rw [hcomm_y, add_pow, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun n hn => ?_
    have hn_le : n ≤ μ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
    have hmul : ∑ k ∈ Finset.range (μ + 1 + 1),
        (-1 : ℂ) ^ (μ + 1 - k) * (Nat.choose (μ + 1) k : ℂ) *
          (((k : ℂ) * (a : ℂ)) ^ n * y ^ (μ - n) * (Nat.choose μ n : ℂ)) =
        (y ^ (μ - n) * (a : ℂ) ^ n * (Nat.choose μ n : ℂ)) *
          ((-1 : ℂ) ^ (μ + 1) * (-1 : ℂ) ^ n *
            ∑ k ∈ Finset.range (μ + 1 + 1),
              (-1 : ℂ) ^ k * (Nat.choose (μ + 1) k : ℂ) * ((0 : ℂ) - (k : ℂ)) ^ n) := by
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkr : k ≤ μ + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hsub : (0 : ℂ) - (k : ℂ) = -(k : ℂ) := by ring
      have hmp : (-1 : ℂ) ^ (μ + 1) * (-1 : ℂ) ^ k = (-1 : ℂ) ^ (μ + 1 - k) := by
        calc (-1 : ℂ) ^ (μ + 1) * (-1 : ℂ) ^ k
            = (-1 : ℂ) ^ (k + (μ + 1 - k)) * (-1 : ℂ) ^ k := by rw [Nat.add_sub_cancel' hkr]
          _ = (-1 : ℂ) ^ (μ + 1 - k) * ((-1 : ℂ) ^ k * (-1 : ℂ) ^ k) := by rw [pow_add]; ring
          _ = (-1 : ℂ) ^ (μ + 1 - k) * (-1 : ℂ) ^ (2 * k) := by rw [← pow_add, two_mul]
          _ = (-1 : ℂ) ^ (μ + 1 - k) := by simp
      rw [hsub, neg_pow (k : ℂ) n, mul_pow, ← hmp]
      have hsq : (-1 : ℂ) ^ n * (-1 : ℂ) ^ n = 1 := by
        rw [← pow_add, ← two_mul]; simp
      trans ((-1 : ℂ) ^ (μ + 1) * (-1 : ℂ) ^ k * (Nat.choose (μ + 1) k : ℂ) *
          ((k : ℂ) ^ n * (a : ℂ) ^ n * y ^ (μ - n) * (Nat.choose μ n : ℂ))) *
          ((-1 : ℂ) ^ n * (-1 : ℂ) ^ n)
      · rw [hsq, mul_one]
      · ring
    rw [hmul, finite_diff_pow_zero n (μ + 1) (by omega) 0, mul_zero, mul_zero]
  change x * ∑ r ∈ Finset.range (μ + 1), (-1 : ℂ) ^ r * (x ^ r / (x - 1) ^ (r + 1)) * D r (y + (a : ℂ)) -
      ∑ r ∈ Finset.range (μ + 1), (-1 : ℂ) ^ r * (x ^ r / (x - 1) ^ (r + 1)) * D r y = y ^ μ
  simp_rw [hD_step, Finset.mul_sum]
  rw [← Finset.sum_sub_distrib]
  have htel : ∀ r ∈ Finset.range (μ + 1),
      x * ((-1 : ℂ) ^ r * (x ^ r / (x - 1) ^ (r + 1)) * (D r y + D (r + 1) y)) -
        (-1 : ℂ) ^ r * (x ^ r / (x - 1) ^ (r + 1)) * D r y =
      (-1 : ℂ) ^ r * (x ^ r / (x - 1) ^ r) * D r y -
        (-1 : ℂ) ^ (r + 1) * (x ^ (r + 1) / (x - 1) ^ (r + 1)) * D (r + 1) y := by
    intro r _
    rw [pow_succ (x - 1) r, pow_succ (-1 : ℂ) r, pow_succ x r]
    have h1 : (x - 1) ^ r ≠ 0 := pow_ne_zero _ hx1
    field_simp [h1, hx1]
    ring
  rw [Finset.sum_congr rfl htel]
  have hsum := Finset.sum_range_sub' (fun r => (-1 : ℂ) ^ r * (x ^ r / (x - 1) ^ r) * D r y) (μ + 1)
  simp only [pow_zero, div_one, one_mul] at hsum
  have hD0 : D 0 y = y ^ μ := by simp [D]
  rw [hsum, hD0, hD_top, mul_zero, sub_zero]

private lemma universalH_sum (a μ N : ℕ) {x : ℂ} (hx : x ≠ 1) (y : ℂ) :
    ∑ t ∈ Finset.range N, x ^ t * (y + (t : ℂ) * (a : ℂ)) ^ μ =
      x ^ N * universalH a μ x (y + (N : ℂ) * (a : ℂ)) - universalH a μ x y := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    have hst := universalH_step a μ hx (y + (N : ℂ) * (a : ℂ))
    have hadd : y + (N : ℂ) * (a : ℂ) + (a : ℂ) = y + ((N + 1 : ℕ) : ℂ) * (a : ℂ) := by
      push_cast; ring
    rw [hadd] at hst
    calc x ^ N * universalH a μ x (y + (N : ℂ) * (a : ℂ)) - universalH a μ x y +
          x ^ N * (y + (N : ℂ) * (a : ℂ)) ^ μ
        = x ^ N * (universalH a μ x (y + (N : ℂ) * (a : ℂ)) + (y + (N : ℂ) * (a : ℂ)) ^ μ) -
            universalH a μ x y := by ring
      _ = x ^ N * (x * universalH a μ x (y + ((N + 1 : ℕ) : ℂ) * (a : ℂ))) -
            universalH a μ x y := by rw [← hst]; ring
      _ = _ := by rw [pow_succ]; ring

private lemma poly_shift_diff_unique (x : ℂ) (hx : x ≠ 1) (P Q : Polynomial ℂ)
    (h : ∀ n : ℕ, x * P.eval ((n : ℂ) + 1) - P.eval (n : ℂ) =
      x * Q.eval ((n : ℂ) + 1) - Q.eval (n : ℂ)) : P = Q := by
  let D := P - Q
  let R := Polynomial.C x * D.comp (Polynomial.X + 1) - D
  have hR_eval : ∀ n : ℕ, R.eval (n : ℂ) = 0 := by
    intro n
    simp only [R, D, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
    have hn := h n
    linear_combination hn
  have hR0' : R = 0 := Polynomial.eq_of_infinite_eval_eq R 0 (by
    refine (Set.infinite_range_of_injective Nat.cast_injective).mono ?_
    rintro _ ⟨n, rfl⟩
    simp [hR_eval n])
  by_contra hne
  have hD0 : D ≠ 0 := sub_ne_zero.mpr hne
  let d := D.natDegree
  have hcoeff_zero : R.coeff d = 0 := by rw [hR0']; simp
  have hD_sum : D = ∑ i ∈ Finset.range (d + 1), Polynomial.C (D.coeff i) * Polynomial.X ^ i :=
    Polynomial.as_sum_range_C_mul_X_pow D
  have hcomp_coeff : (D.comp (Polynomial.X + 1)).coeff d = D.coeff d := by
    conv_lhs => rw [hD_sum]
    simp only [Polynomial.sum_comp, Polynomial.mul_comp, Polynomial.C_comp,
      Polynomial.pow_comp, Polynomial.X_comp, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul]
    rw [Finset.sum_range_succ]
    have hlt : ∑ i ∈ Finset.range d, D.coeff i * ((Polynomial.X + 1) ^ i).coeff d = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      have hid : i < d := Finset.mem_range.mp hi
      have hdeg : ((Polynomial.X + (1 : Polynomial ℂ)) ^ i).natDegree < d := by
        rw [← map_one Polynomial.C]
        have hm : Polynomial.Monic (Polynomial.X + Polynomial.C (1 : ℂ)) := Polynomial.monic_X_add_C 1
        have hnd : (Polynomial.X + Polynomial.C (1 : ℂ)).natDegree = 1 := Polynomial.natDegree_X_add_C 1
        rw [hm.natDegree_pow, hnd, mul_one]
        exact hid
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hdeg, mul_zero]
    have htop : ((Polynomial.X + (1 : Polynomial ℂ)) ^ d).coeff d = 1 := by
      rw [← map_one Polynomial.C]
      have hm : Polynomial.Monic ((Polynomial.X + Polynomial.C (1 : ℂ)) ^ d) :=
        (Polynomial.monic_X_add_C 1).pow d
      have hnd : ((Polynomial.X + Polynomial.C (1 : ℂ)) ^ d).natDegree = d := by
        rw [(Polynomial.monic_X_add_C 1).natDegree_pow, Polynomial.natDegree_X_add_C 1, mul_one]
      simpa [hnd] using hm.coeff_natDegree
    rw [hlt, htop, zero_add, mul_one]
  have hR_coeff : R.coeff d = (x - 1) * D.coeff d := by
    simp only [R, Polynomial.coeff_sub, Polynomial.coeff_C_mul, hcomp_coeff]
    ring
  rw [hR_coeff, mul_eq_zero, sub_eq_zero] at hcoeff_zero
  rcases hcoeff_zero with rfl | hc
  · exact hx rfl
  · exact Polynomial.leadingCoeff_ne_zero.mpr hD0 hc

private lemma poly_exp_shift_unique (x : ℂ) (hx0 : x ≠ 0) (hx1 : x ≠ 1) (P Q : Polynomial ℂ)
    (C D : ℂ) (h : ∀ M : ℕ, x ^ M * P.eval (M : ℂ) - C = x ^ M * Q.eval (M : ℂ) - D) :
    C = D := by
  let R := P - Q
  have hstep : ∀ M : ℕ, x * R.eval ((M : ℂ) + 1) - R.eval (M : ℂ) = 0 := by
    intro M
    have hM := h M
    have hM1 := h (M + 1)
    have hdiff : x ^ (M + 1) * R.eval ((M + 1 : ℕ) : ℂ) = x ^ M * R.eval (M : ℂ) := by
      simp only [R, Polynomial.eval_sub]
      linear_combination hM1 - hM
    rw [pow_succ] at hdiff
    have hxM : x ^ M ≠ 0 := pow_ne_zero _ hx0
    have hcast : ((M + 1 : ℕ) : ℂ) = (M : ℂ) + 1 := by push_cast; ring
    rw [hcast] at hdiff
    have hmul : x ^ M * (x * R.eval ((M : ℂ) + 1) - R.eval (M : ℂ)) = 0 := by
      linear_combination hdiff
    exact (mul_eq_zero.mp hmul).resolve_left hxM
  have hR0 : R = 0 := poly_shift_diff_unique x hx1 R 0 (fun M => by simpa using hstep M)
  have h0 := h 0
  have hR_at0 : P.eval 0 = Q.eval 0 := by
    have := congrArg (Polynomial.eval 0) hR0
    simp only [R, Polynomial.eval_sub, Polynomial.eval_zero, sub_eq_zero] at this
    exact this
  simp only [pow_zero, one_mul, Nat.cast_zero, hR_at0] at h0
  linear_combination -h0

private lemma eulerPoly_eq_shift_sum (μ : ℕ) (hμ : 1 ≤ μ) (lam : ℂ) :
    eulerPoly μ lam = ∑ j ∈ Finset.range μ, (eulerian μ j : ℂ) * lam ^ (j + 1) := by
  unfold eulerPoly
  rw [Finset.sum_range_succ']
  have hself : (eulerian μ μ : ℂ) = 0 := by
    have hfd := finite_diff_pow_zero μ (μ + 1) (Nat.lt_succ_self μ) ((μ + 1 : ℕ) : ℂ)
    unfold eulerian
    push_cast
    have hrw : ∑ k ∈ Finset.range (μ + 1),
        (-1 : ℂ) ^ k * (Nat.choose (μ + 1) k : ℂ) * ((μ - k + 1 : ℕ) : ℂ) ^ μ =
        ∑ k ∈ Finset.range (μ + 2),
          (-1 : ℂ) ^ k * (Nat.choose (μ + 1) k : ℂ) * (((μ + 1 : ℕ) : ℂ) - (k : ℂ)) ^ μ := by
      rw [Finset.sum_range_succ (n := μ + 1)]
      have hlast : (-1 : ℂ) ^ (μ + 1) * (Nat.choose (μ + 1) (μ + 1) : ℂ) *
          (((μ + 1 : ℕ) : ℂ) - ((μ + 1 : ℕ) : ℂ)) ^ μ = 0 := by
        rw [sub_self, zero_pow (by omega), mul_zero]
      rw [hlast, add_zero]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkm : k ≤ μ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      congr 1
      rw [show μ - k + 1 = (μ + 1) - k by omega, Nat.cast_sub (by omega)]
    push_cast at hfd hrw
    rw [hrw, hfd]
  simp only [Nat.sub_zero, pow_zero, mul_one, hself, zero_mul, add_zero]
  have hsymm : ∀ j ∈ Finset.range μ,
      (eulerian μ (μ - (j + 1)) : ℂ) = (eulerian μ j : ℂ) := by
    intro j hj
    have hjμ : j < μ := Finset.mem_range.mp hj
    have h1 := eulerian_reflect_sum μ (j + 1) (by omega)
    have hrw : (-1 : ℂ) ^ (μ - (j + 1)) *
        ∑ t ∈ Finset.range (j + 1 + 1),
          (-1 : ℂ) ^ t * (Nat.choose (μ + 1) (j + 1 - t) : ℂ) * (t : ℂ) ^ μ =
        (-1 : ℂ) ^ μ * (eulerian μ j : ℂ) := by
      rw [show j + 1 + 1 = j + 2 from rfl,
        ← Finset.sum_range_reflect (fun t => (-1 : ℂ) ^ t * (Nat.choose (μ + 1) (j + 1 - t) : ℂ) * (t : ℂ) ^ μ) (j + 2)]
      simp only [show j + 2 - 1 = j + 1 by omega]
      have hsplit : ∑ t ∈ Finset.range (j + 2),
          (-1 : ℂ) ^ (j + 1 - t) * (Nat.choose (μ + 1) (j + 1 - (j + 1 - t)) : ℂ) * ((j + 1 - t : ℕ) : ℂ) ^ μ =
          (eulerian μ j : ℂ) * (-1 : ℂ) ^ (j + 1) := by
        rw [Finset.sum_range_succ]
        have hlast : (-1 : ℂ) ^ (j + 1 - (j + 1)) *
            (Nat.choose (μ + 1) (j + 1 - (j + 1 - (j + 1))) : ℂ) * ((j + 1 - (j + 1) : ℕ) : ℂ) ^ μ = 0 := by
          simp [Nat.ne_of_gt hμ]
        rw [hlast, add_zero]
        unfold eulerian
        push_cast
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun t ht => ?_
        have htj : t ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
        rw [show j + 1 - (j + 1 - t) = t by omega]
        rw [show ((j - t : ℕ) : ℂ) + 1 = ((j + 1 - t : ℕ) : ℂ) by
          exact_mod_cast (show j - t + 1 = j + 1 - t by omega)]
        have hmp : (-1 : ℂ) ^ (j + 1 - t) = (-1 : ℂ) ^ t * (-1 : ℂ) ^ (j + 1) := by
          calc (-1 : ℂ) ^ (j + 1 - t)
              = (-1 : ℂ) ^ (j + 1 - t) * ((-1 : ℂ) ^ t * (-1 : ℂ) ^ t) := by
                rw [← pow_add, ← two_mul]; simp
            _ = (-1 : ℂ) ^ t * ((-1 : ℂ) ^ t * (-1 : ℂ) ^ (j + 1 - t)) := by ring
            _ = (-1 : ℂ) ^ t * (-1 : ℂ) ^ (j + 1) := by
                rw [← pow_add, Nat.add_sub_cancel' (by omega)]
        rw [hmp]
        ring
      rw [hsplit]
      have hmp2 : (-1 : ℂ) ^ (μ - (j + 1)) * (-1 : ℂ) ^ (j + 1) = (-1 : ℂ) ^ μ := by
        rw [← pow_add, Nat.sub_add_cancel (by omega)]
      calc (-1 : ℂ) ^ (μ - (j + 1)) * ((eulerian μ j : ℂ) * (-1 : ℂ) ^ (j + 1))
          = (eulerian μ j : ℂ) * ((-1 : ℂ) ^ (μ - (j + 1)) * (-1 : ℂ) ^ (j + 1)) := by ring
        _ = _ := by rw [hmp2]; ring
    rw [hrw] at h1
    have hsq : (-1 : ℂ) ^ μ * (-1 : ℂ) ^ μ = 1 := by rw [← pow_add, ← two_mul]; simp
    calc (eulerian μ (μ - (j + 1)) : ℂ)
        = ((-1 : ℂ) ^ μ * (-1 : ℂ) ^ μ) * (eulerian μ (μ - (j + 1)) : ℂ) := by rw [hsq, one_mul]
      _ = (-1 : ℂ) ^ μ * ((-1 : ℂ) ^ μ * (eulerian μ (μ - (j + 1)) : ℂ)) := by ring
      _ = (-1 : ℂ) ^ μ * ((-1 : ℂ) ^ μ * (eulerian μ j : ℂ)) := by rw [h1]
      _ = ((-1 : ℂ) ^ μ * (-1 : ℂ) ^ μ) * (eulerian μ j : ℂ) := by ring
      _ = _ := by rw [hsq, one_mul]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [hsymm j hj]

theorem prove_claim_4 : claim_4 := by
  intro A m lam μ hAne hpos _ _ hmin a1 hlam0 hlam1 hlampow hμ
  have ha1_pos : 0 < a1 := by
    cases A with
    | nil => exact absurd rfl hAne
    | cons x _ => exact hpos x List.mem_cons_self
  have hnr := nrSet_eq_nrFinset hAne hpos hmin
  have hsum_nr : sylvWeightedPowerSum A lam μ =
      ∑ i ∈ Finset.Icc 1 (a1 - 1),
        ∑ t ∈ Finset.range ((m i - i) / a1), lam ^ (i + t * a1) * ((i + t * a1 : ℕ) : ℂ) ^ μ := by
    unfold sylvWeightedPowerSum
    rw [← (Set.equivOfEq hnr.symm).tsum_eq (fun n : ↥(nrSet A) => lam ^ (n : ℕ) * ((n : ℕ) : ℂ) ^ μ)]
    simp only [Set.equivOfEq_apply]
    have hts : (∑' n : ↥(nrFinset A m : Set ℕ), lam ^ (n : ℕ) * ((n : ℕ) : ℂ) ^ μ) =
        ∑ n ∈ nrFinset A m, lam ^ n * (n : ℂ) ^ μ :=
      Finset.tsum_subtype (nrFinset A m) (fun n : ℕ => lam ^ n * (n : ℂ) ^ μ)
    rw [hts, sum_nrFinset hAne hpos]
  have hblock : ∀ i ∈ Finset.Icc 1 (a1 - 1),
      ∑ t ∈ Finset.range ((m i - i) / a1), lam ^ (i + t * a1) * ((i + t * a1 : ℕ) : ℂ) ^ μ =
        lam ^ (m i) * universalH a1 μ (lam ^ a1) (m i : ℂ) -
          lam ^ i * universalH a1 μ (lam ^ a1) (i : ℂ) := by
    intro i hi
    have hi_lt : i < a1 := by simp only [Finset.mem_Icc] at hi; omega
    have hi_ge : 1 ≤ i := (Finset.mem_Icc.mp hi).1
    obtain ⟨_, hmi_mod, _, _⟩ := hmin.2 i hi_ge hi_lt
    have hdiv : i + ((m i - i) / a1) * a1 = m i := by
      have hm := Nat.mod_add_div (m i) a1
      rw [hmi_mod] at hm
      have hle : i ≤ m i := by
        by_contra hlt
        have : m i < a1 := by omega
        rw [Nat.mod_eq_of_lt this] at hmi_mod
        omega
      have : (m i - i) / a1 = m i / a1 := by
        rw [mul_comm] at hm
        have hsub : m i - i = (m i / a1) * a1 := by omega
        rw [hsub, Nat.mul_div_cancel _ ha1_pos]
      rw [this, mul_comm]
      exact hm
    have hts : ∑ t ∈ Finset.range ((m i - i) / a1), lam ^ (i + t * a1) * ((i + t * a1 : ℕ) : ℂ) ^ μ =
        lam ^ i * ∑ t ∈ Finset.range ((m i - i) / a1), (lam ^ a1) ^ t * ((i : ℂ) + (t : ℂ) * (a1 : ℂ)) ^ μ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [pow_add, pow_mul', ← pow_mul']
      push_cast
      ring
    rw [hts, universalH_sum a1 μ ((m i - i) / a1) hlampow (i : ℂ)]
    have hcast : (i : ℂ) + (((m i - i) / a1 : ℕ) : ℂ) * (a1 : ℂ) = (m i : ℂ) := by
      exact_mod_cast hdiv
    have hpow : lam ^ i * (lam ^ a1) ^ ((m i - i) / a1) = lam ^ (m i) := by
      rw [← pow_mul', ← pow_add, hdiv]
    rw [hcast, mul_sub, ← mul_assoc, hpow]
  have hsum_all : sylvWeightedPowerSum A lam μ =
      (∑ i ∈ Finset.range a1, lam ^ (m i) * universalH a1 μ (lam ^ a1) (m i : ℂ)) -
        ∑ i ∈ Finset.range a1, lam ^ i * universalH a1 μ (lam ^ a1) (i : ℂ) := by
    rw [hsum_nr, Finset.sum_congr rfl hblock, Finset.sum_sub_distrib]
    have hsplit : Finset.range a1 = insert 0 (Finset.Icc 1 (a1 - 1)) := by
      ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hsplit, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
    simp only [hmin.1, pow_zero, Nat.cast_zero, one_mul]
    ring
  have hpart1 : ∑ i ∈ Finset.range a1, lam ^ (m i) * universalH a1 μ (lam ^ a1) (m i : ℂ) =
      ∑ n ∈ Finset.range (μ + 1),
        (((-(a1 : ℂ)) ^ n) / (lam ^ a1 - 1) ^ (n + 1)) * (Nat.choose μ n : ℂ) *
          (∑ j ∈ Finset.range (n + 1), (eulerian n (n - j) : ℂ) * lam ^ (j * a1)) *
          (∑ i ∈ Finset.range a1, ((m i : ℂ) ^ (μ - n)) * lam ^ (m i)) := by
    unfold universalH eulerPoly
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n _ => ?_
    refine Finset.sum_congr rfl fun i _ => ?_
    have hj : ∀ j : ℕ, (lam ^ a1) ^ j = lam ^ (j * a1) := fun j => by
      rw [← pow_mul, mul_comm a1 j]
    simp_rw [hj]
    ring
  have hpart2 : - ∑ i ∈ Finset.range a1, lam ^ i * universalH a1 μ (lam ^ a1) (i : ℂ) =
      (((-1 : ℂ) ^ (μ + 1)) / (lam - 1) ^ (μ + 1)) *
        ∑ j ∈ Finset.range (μ + 1), (eulerian μ (μ - j) : ℂ) * lam ^ j := by
    let P_poly : Polynomial ℂ :=
      ∑ i ∈ Finset.range a1, Polynomial.C (lam ^ i) *
        ∑ n ∈ Finset.range (μ + 1),
          Polynomial.C ((((-(a1 : ℂ)) ^ n) / (lam ^ a1 - 1) ^ (n + 1)) *
            (Nat.choose μ n : ℂ) * eulerPoly n (lam ^ a1)) *
          (Polynomial.C (i : ℂ) + Polynomial.C (a1 : ℂ) * Polynomial.X) ^ (μ - n)
    let Q_poly : Polynomial ℂ :=
      ∑ n ∈ Finset.range (μ + 1),
        Polynomial.C ((((-1 : ℂ) ^ n) / (lam - 1) ^ (n + 1)) *
          (Nat.choose μ n : ℂ) * eulerPoly n lam) *
        (Polynomial.C (a1 : ℂ) * Polynomial.X) ^ (μ - n)
    have hP_eval : ∀ M : ℕ, P_poly.eval (M : ℂ) =
        ∑ i ∈ Finset.range a1, lam ^ i * universalH a1 μ (lam ^ a1) ((i : ℂ) + (M : ℂ) * (a1 : ℂ)) := by
      intro M
      simp only [P_poly, universalH, Polynomial.eval_finsetSum, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      ring
    have hQ_eval : ∀ M : ℕ, Q_poly.eval (M : ℂ) = universalH 1 μ lam ((M * a1 : ℕ) : ℂ) := by
      intro M
      simp only [Q_poly, universalH, Nat.cast_one, Polynomial.eval_finsetSum, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
      refine Finset.sum_congr rfl fun n _ => ?_
      push_cast
      rw [mul_comm (a1 : ℂ) (M : ℂ)]
    have hmatch : ∀ M : ℕ,
        (lam ^ a1) ^ M * P_poly.eval (M : ℂ) - ∑ i ∈ Finset.range a1, lam ^ i * universalH a1 μ (lam ^ a1) (i : ℂ) =
        (lam ^ a1) ^ M * Q_poly.eval (M : ℂ) - universalH 1 μ lam 0 := by
      intro M
      have h1 : (lam ^ a1) ^ M * P_poly.eval (M : ℂ) -
          ∑ i ∈ Finset.range a1, lam ^ i * universalH a1 μ (lam ^ a1) (i : ℂ) =
          ∑ n ∈ Finset.range (M * a1), lam ^ n * (n : ℂ) ^ μ := by
        rw [hP_eval M, Finset.mul_sum, ← Finset.sum_sub_distrib]
        have hLHS : ∑ i ∈ Finset.range a1,
            ((lam ^ a1) ^ M * (lam ^ i * universalH a1 μ (lam ^ a1) ((i : ℂ) + (M : ℂ) * (a1 : ℂ))) -
              lam ^ i * universalH a1 μ (lam ^ a1) (i : ℂ)) =
            ∑ i ∈ Finset.range a1, ∑ t ∈ Finset.range M,
              lam ^ (i + t * a1) * ((i + t * a1 : ℕ) : ℂ) ^ μ := by
          refine Finset.sum_congr rfl fun i _ => ?_
          have hsum_u := universalH_sum a1 μ M hlampow (i : ℂ)
          have hlhs' : (lam ^ a1) ^ M * (lam ^ i * universalH a1 μ (lam ^ a1) ((i : ℂ) + (M : ℂ) * (a1 : ℂ))) -
              lam ^ i * universalH a1 μ (lam ^ a1) (i : ℂ) =
              lam ^ i * ((lam ^ a1) ^ M * universalH a1 μ (lam ^ a1) ((i : ℂ) + (M : ℂ) * (a1 : ℂ)) -
                universalH a1 μ (lam ^ a1) (i : ℂ)) := by ring
          rw [hlhs', ← hsum_u, Finset.mul_sum]
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [pow_add, pow_mul', ← pow_mul']
          push_cast
          ring
        rw [hLHS, Finset.sum_comm]
        have hgrid : ∑ t ∈ Finset.range M, ∑ i ∈ Finset.range a1,
            lam ^ (i + t * a1) * ((i + t * a1 : ℕ) : ℂ) ^ μ =
            ∑ n ∈ Finset.range (M * a1), lam ^ n * (n : ℂ) ^ μ := by
          rw [← Finset.sum_product']
          refine Finset.sum_nbij' (fun p => p.2 + p.1 * a1) (fun n => (n / a1, n % a1)) ?_ ?_ ?_ ?_ ?_
          · rintro ⟨t, i⟩ hp
            simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_range] at hp ⊢
            nlinarith
          · intro n hn
            simp only [Finset.mem_coe, Finset.mem_range, Finset.mem_product] at hn ⊢
            exact ⟨Nat.div_lt_of_lt_mul (by nlinarith), Nat.mod_lt n ha1_pos⟩
          · rintro ⟨t, i⟩ hp
            simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_range] at hp
            ext <;> dsimp
            · rw [Nat.add_mul_div_right _ _ ha1_pos, Nat.div_eq_of_lt hp.2, zero_add]
            · rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hp.2]
          · intro n _
            dsimp
            rw [add_comm, mul_comm (n / a1) a1]
            exact Nat.div_add_mod n a1
          · rintro ⟨t, i⟩ _; rfl
        exact hgrid
      have h2 : (lam ^ a1) ^ M * Q_poly.eval (M : ℂ) - universalH 1 μ lam 0 =
          ∑ n ∈ Finset.range (M * a1), lam ^ n * (n : ℂ) ^ μ := by
        rw [hQ_eval M]
        have hsum_u := universalH_sum 1 μ (M * a1) hlam1 (0 : ℂ)
        simp only [zero_add, Nat.cast_one, mul_one] at hsum_u
        rw [← pow_mul, mul_comm a1 M, hsum_u]
      rw [h1, h2]
    have hlamp0 : lam ^ a1 ≠ 0 := pow_ne_zero _ hlam0
    have hconst := poly_exp_shift_unique (lam ^ a1) hlamp0 hlampow P_poly Q_poly
      (∑ i ∈ Finset.range a1, lam ^ i * universalH a1 μ (lam ^ a1) (i : ℂ))
      (universalH 1 μ lam 0) hmatch
    rw [hconst]
    have hu0 : universalH 1 μ lam 0 =
        (((-1 : ℂ) ^ μ) / (lam - 1) ^ (μ + 1)) * eulerPoly μ lam := by
      unfold universalH
      rw [Finset.sum_range_succ]
      have hz : ∑ n ∈ Finset.range μ,
          (((-(1 : ℕ) : ℂ) ^ n) / (lam - 1) ^ (n + 1)) * (Nat.choose μ n : ℂ) * eulerPoly n lam *
            (0 : ℂ) ^ (μ - n) = 0 := by
        refine Finset.sum_eq_zero fun n hn => ?_
        have hnμ : n < μ := Finset.mem_range.mp hn
        rw [zero_pow (by omega), mul_zero]
      rw [hz, zero_add]
      simp [Nat.sub_self, pow_zero, mul_one]
    rw [hu0]
    unfold eulerPoly
    rw [pow_succ (-1 : ℂ) μ]
    ring
  rw [hsum_all, hpart1, sub_eq_add_neg, hpart2]

theorem prove_claim_7 : claim_7 := by
  intro a d k m lam μ ha hd hgcd hk2 hka hmres hlam0 hlam1 hlampow hμ
  have hne := arithSeq_ne_nil hk2 (a := a) (d := d)
  have hpos := arithSeq_pos ha (d := d) (k := k)
  have hnr := nrSet_eq_nrFinset hne hpos hmres
  have hhead : (arithSeq a d k).head! = a := arithSeq_head! hk2
  have hsum_nr : sylvWeightedPowerSum (arithSeq a d k) lam μ =
      ∑ i ∈ Finset.Icc 1 (a - 1),
        ∑ t ∈ Finset.range ((m i - i) / a), lam ^ (i + t * a) * ((i + t * a : ℕ) : ℂ) ^ μ := by
    unfold sylvWeightedPowerSum
    rw [← (Set.equivOfEq hnr.symm).tsum_eq
      (fun n : ↥(nrSet (arithSeq a d k)) => lam ^ (n : ℕ) * ((n : ℕ) : ℂ) ^ μ)]
    simp only [Set.equivOfEq_apply]
    have hts : (∑' n : ↥(nrFinset (arithSeq a d k) m : Set ℕ), lam ^ (n : ℕ) * ((n : ℕ) : ℂ) ^ μ) =
        ∑ n ∈ nrFinset (arithSeq a d k) m, lam ^ n * (n : ℂ) ^ μ :=
      Finset.tsum_subtype (nrFinset (arithSeq a d k) m) (fun n : ℕ => lam ^ n * (n : ℂ) ^ μ)
    rw [hts, sum_nrFinset hne hpos, hhead]
  have hpart1 : sylvWeightedPowerSum (arithSeq a d k) lam μ =
      (1 / ((μ : ℂ) + 1)) *
        ∑ n ∈ Finset.range (μ + 1),
          (Nat.choose (μ + 1) n : ℂ) * (bernoulli n : ℂ) * (a : ℂ) ^ ((n : ℤ) - 1) *
            ∑ i ∈ Finset.Icc 1 (a - 1), (((m i : ℂ) ^ (μ + 1 - n)) - (i : ℂ) ^ (μ + 1 - n)) * lam ^ (m i) := by
    have hblock : ∀ i ∈ Finset.Icc 1 (a - 1),
        ∑ t ∈ Finset.range ((m i - i) / a), lam ^ (i + t * a) * ((i + t * a : ℕ) : ℂ) ^ μ =
          (1 / ((μ : ℂ) + 1)) *
            ∑ n ∈ Finset.range (μ + 1),
              (Nat.choose (μ + 1) n : ℂ) * (bernoulli n : ℂ) * (a : ℂ) ^ ((n : ℤ) - 1) *
                (((m i : ℂ) ^ (μ + 1 - n)) - (i : ℂ) ^ (μ + 1 - n)) * lam ^ (m i) := by
      intro i hi
      simp only [Finset.mem_Icc] at hi
      have hm_res := hmres.2 i hi.1 (by omega)
      rw [hhead] at hm_res
      obtain ⟨_, hmi_mod, _, _⟩ := hm_res
      have hdiv : i + ((m i - i) / a) * a = m i := by
        have hm := Nat.mod_add_div (m i) a
        rw [hmi_mod] at hm
        have hle : i ≤ m i := by
          by_contra hlt
          have : m i < a := by omega
          rw [Nat.mod_eq_of_lt this] at hmi_mod
          omega
        have : (m i - i) / a = m i / a := by
          rw [mul_comm] at hm
          have hsub : m i - i = (m i / a) * a := by omega
          rw [hsub, Nat.mul_div_cancel _ ha]
        rw [this, mul_comm]
        exact hm
      have hlam_mi : lam ^ (m i) = lam ^ i := by
        rw [← hdiv, pow_add, pow_mul', hlampow, one_pow, mul_one]
      have hts : ∑ t ∈ Finset.range ((m i - i) / a), lam ^ (i + t * a) * ((i + t * a : ℕ) : ℂ) ^ μ =
          lam ^ (m i) * ∑ t ∈ Finset.range ((m i - i) / a), ((i + t * a : ℕ) : ℂ) ^ μ := by
        rw [hlam_mi, Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [pow_add, pow_mul', hlampow, one_pow, mul_one]
      have hbern := congrArg (Rat.cast (K := ℂ)) (sum_t_pow_eq_bern_diff i ((m i - i) / a) a μ ha)
      rw [hdiv] at hbern
      push_cast at hbern
      have hmu1 : ((μ : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero μ
      have haC : (a : ℂ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt ha
      have hbern' : ∑ t ∈ Finset.range ((m i - i) / a), ((i + t * a : ℕ) : ℂ) ^ μ =
          (1 / ((μ : ℂ) + 1)) * ∑ n ∈ Finset.range (μ + 1),
            (Nat.choose (μ + 1) n : ℂ) * (bernoulli n : ℂ) * (a : ℂ) ^ ((n : ℤ) - 1) *
              ((m i : ℂ) ^ (μ + 1 - n) - (i : ℂ) ^ (μ + 1 - n)) := by
        rw [show (∑ t ∈ Finset.range ((m i - i) / a), ((i + t * a : ℕ) : ℂ) ^ μ) =
            ∑ x ∈ Finset.range ((m i - i) / a), ((i : ℂ) + (x : ℂ) * (a : ℂ)) ^ μ by
          refine Finset.sum_congr rfl fun x _ => by push_cast; ring]
        rw [← hbern]
        field_simp [hmu1]
        refine Finset.sum_congr rfl fun x _ => by ring
      rw [hts, hbern', mul_left_comm (lam ^ (m i)), Finset.mul_sum, Finset.mul_sum]
      conv_rhs => rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => by ring
    rw [hsum_nr, Finset.sum_congr rfl hblock, ← Finset.mul_sum, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun n _ => ?_
    have hrew : ∀ i ∈ Finset.Icc 1 (a - 1),
        (Nat.choose (μ + 1) n : ℂ) * (bernoulli n : ℂ) * (a : ℂ) ^ ((n : ℤ) - 1) *
            ((m i : ℂ) ^ (μ + 1 - n) - (i : ℂ) ^ (μ + 1 - n)) * lam ^ (m i) =
          ((Nat.choose (μ + 1) n : ℂ) * (bernoulli n : ℂ) * (a : ℂ) ^ ((n : ℤ) - 1)) *
            (((m i : ℂ) ^ (μ + 1 - n) - (i : ℂ) ^ (μ + 1 - n)) * lam ^ (m i)) := by
      intro i _; ring
    rw [Finset.sum_congr rfl hrew, ← Finset.mul_sum]
  have hpart2 : sylvWeightedPowerSum (arithSeq a d k) lam μ =
      (1 / ((μ : ℂ) + 1)) *
        ∑ n ∈ Finset.range (μ + 1),
          (Nat.choose (μ + 1) n : ℂ) * (bernoulli n : ℂ) * (a : ℂ) ^ ((n : ℤ) - 1) *
            ∑ i ∈ Finset.Icc 1 (a - 1), ((m i : ℂ) ^ (μ + 1 - n)) * lam ^ (m i) +
      (((-1 : ℂ) ^ (μ + 1)) / (lam - 1) ^ (μ + 1)) *
        ∑ j ∈ Finset.range μ, (eulerian μ j : ℂ) * lam ^ (j + 1) := by
    rw [hpart1]
    have hlam_mi : ∀ i ∈ Finset.Icc 1 (a - 1), lam ^ (m i) = lam ^ i := by
      intro i hi
      simp only [Finset.mem_Icc] at hi
      have hm_res := hmres.2 i hi.1 (by omega)
      rw [hhead] at hm_res
      obtain ⟨_, hmi_mod, _, _⟩ := hm_res
      have hdiv : i + ((m i - i) / a) * a = m i := by
        have hm := Nat.mod_add_div (m i) a
        rw [hmi_mod] at hm
        have hle : i ≤ m i := by
          by_contra hlt
          have : m i < a := by omega
          rw [Nat.mod_eq_of_lt this] at hmi_mod
          omega
        have : (m i - i) / a = m i / a := by
          rw [mul_comm] at hm
          have hsub : m i - i = (m i / a) * a := by omega
          rw [hsub, Nat.mul_div_cancel _ ha]
        rw [this, mul_comm]
        exact hm
      rw [← hdiv, pow_add, pow_mul', hlampow, one_pow, mul_one]
    have hsplit : ∑ n ∈ Finset.range (μ + 1),
        (Nat.choose (μ + 1) n : ℂ) * (bernoulli n : ℂ) * (a : ℂ) ^ ((n : ℤ) - 1) *
          ∑ i ∈ Finset.Icc 1 (a - 1), (((m i : ℂ) ^ (μ + 1 - n)) - (i : ℂ) ^ (μ + 1 - n)) * lam ^ (m i) =
        (∑ n ∈ Finset.range (μ + 1),
          (Nat.choose (μ + 1) n : ℂ) * (bernoulli n : ℂ) * (a : ℂ) ^ ((n : ℤ) - 1) *
            ∑ i ∈ Finset.Icc 1 (a - 1), ((m i : ℂ) ^ (μ + 1 - n)) * lam ^ (m i)) -
        ∑ n ∈ Finset.range (μ + 1),
          (Nat.choose (μ + 1) n : ℂ) * (bernoulli n : ℂ) * (a : ℂ) ^ ((n : ℤ) - 1) *
            ∑ i ∈ Finset.Icc 1 (a - 1), ((i : ℂ) ^ (μ + 1 - n)) * lam ^ i := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [← mul_sub, ← Finset.sum_sub_distrib]
      congr 1
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [hlam_mi i hi]
      ring
    rw [hsplit, mul_sub]
    have hi_tail : - ((1 / ((μ : ℂ) + 1)) * ∑ n ∈ Finset.range (μ + 1),
        (Nat.choose (μ + 1) n : ℂ) * (bernoulli n : ℂ) * (a : ℂ) ^ ((n : ℤ) - 1) *
          ∑ i ∈ Finset.Icc 1 (a - 1), ((i : ℂ) ^ (μ + 1 - n)) * lam ^ i) =
        (((-1 : ℂ) ^ (μ + 1)) / (lam - 1) ^ (μ + 1)) *
          ∑ j ∈ Finset.range μ, (eulerian μ j : ℂ) * lam ^ (j + 1) := by
      obtain ⟨G_poly, hG_def⟩ : ∃ G : Polynomial ℂ, G =
          Polynomial.C (1 / ((μ : ℂ) + 1)) *
            ∑ n ∈ Finset.range (μ + 1),
              Polynomial.C ((Nat.choose (μ + 1) n : ℂ) * (bernoulli n : ℂ) * (a : ℂ) ^ ((n : ℤ) - 1)) *
                ∑ i ∈ Finset.range a, Polynomial.C (lam ^ i) * (Polynomial.X + Polynomial.C (i : ℂ)) ^ (μ + 1 - n) :=
        ⟨_, rfl⟩
      obtain ⟨U_poly, hU_def⟩ : ∃ U : Polynomial ℂ, U =
          ∑ n ∈ Finset.range (μ + 1),
            Polynomial.C ((((-1 : ℂ) ^ n) / (lam - 1) ^ (n + 1)) *
              (Nat.choose μ n : ℂ) * eulerPoly n lam) * Polynomial.X ^ (μ - n) :=
        ⟨_, rfl⟩
      have hgeom : ∑ i ∈ Finset.range a, lam ^ i = 0 := by
        rw [geom_sum_eq hlam1, hlampow, sub_self, zero_div]
      have hG_nat : ∀ Y : ℕ, lam * G_poly.eval ((Y : ℂ) + 1) - G_poly.eval (Y : ℂ) = (Y : ℂ) ^ μ := by
        intro Y
        have heval_nat : ∀ Z : ℕ,
            G_poly.eval (Z : ℂ) =
              ((a : ℂ) ^ μ / ((μ : ℂ) + 1)) *
                ∑ i ∈ Finset.range a, lam ^ i * (((Polynomial.bernoulli (μ + 1)).eval (((Z + i : ℕ) : ℚ) / (a : ℚ)) : ℚ) : ℂ) := by
          intro Z
          have hbern_q : ∀ i : ℕ,
              (((Polynomial.bernoulli (μ + 1)).eval (((Z + i : ℕ) : ℚ) / (a : ℚ)) : ℚ) : ℂ) =
                ∑ n ∈ Finset.range (μ + 1),
                  (Nat.choose (μ + 1) n : ℂ) * (bernoulli n : ℂ) *
                    (((Z + i : ℕ) : ℂ) ^ (μ + 1 - n) / (a : ℂ) ^ (μ + 1 - n)) +
                  (bernoulli (μ + 1) : ℂ) := by
            intro i
            have hbq := Polynomial.bernoulli_def (μ + 1)
            have hq := congrArg (Polynomial.eval (((Z + i : ℕ) : ℚ) / (a : ℚ))) hbq
            simp only [Polynomial.eval_finsetSum, Polynomial.eval_monomial] at hq
            rw [← Finset.sum_range_reflect _ (μ + 2), Finset.sum_range_succ] at hq
            simp only [show μ + 2 - 1 - (μ + 1) = 0 by omega, Nat.sub_zero, pow_zero, mul_one,
              Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, one_mul] at hq
            have hq' : (Polynomial.bernoulli (μ + 1)).eval (((Z + i : ℕ) : ℚ) / (a : ℚ)) =
                ∑ n ∈ Finset.range (μ + 1),
                  (Nat.choose (μ + 1) n : ℚ) * bernoulli n *
                    ((((Z + i : ℕ) : ℚ) / (a : ℚ)) ^ (μ + 1 - n)) +
                  bernoulli (μ + 1) := by
              rw [hq]
              congr 1
              refine Finset.sum_congr rfl fun n hn => ?_
              have hn_le : n ≤ μ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
              rw [show μ + 2 - 1 - n = μ + 1 - n by omega,
                show μ + 1 - (μ + 1 - n) = n by omega, Nat.choose_symm (by omega : n ≤ μ + 1)]
              ring
            have hqc := congrArg (Rat.cast (K := ℂ)) hq'
            simp only [Rat.cast_add, Rat.cast_sum, Rat.cast_mul, Rat.cast_natCast, Rat.cast_pow,
              Rat.cast_div] at hqc
            rw [hqc]
            congr 1
            refine Finset.sum_congr rfl fun n _ => ?_
            rw [div_pow]
          rw [hG_def]
          simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_finsetSum,
            Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X]
          have hadd_zero : ((a : ℂ) ^ μ / ((μ : ℂ) + 1)) *
              ∑ i ∈ Finset.range a, lam ^ i * (bernoulli (μ + 1) : ℂ) = 0 := by
            rw [← Finset.sum_mul, hgeom, zero_mul, mul_zero]
          have haC : (a : ℂ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt ha
          have hstep1 : (1 / ((μ : ℂ) + 1)) * ∑ n ∈ Finset.range (μ + 1),
                (Nat.choose (μ + 1) n : ℂ) * (bernoulli n : ℂ) * (a : ℂ) ^ ((n : ℤ) - 1) *
                  ∑ i ∈ Finset.range a, lam ^ i * ((Z : ℂ) + (i : ℂ)) ^ (μ + 1 - n) =
              ((a : ℂ) ^ μ / ((μ : ℂ) + 1)) * ∑ i ∈ Finset.range a, lam ^ i *
                  ∑ n ∈ Finset.range (μ + 1),
                    (Nat.choose (μ + 1) n : ℂ) * (bernoulli n : ℂ) *
                      (((Z + i : ℕ) : ℂ) ^ (μ + 1 - n) / (a : ℂ) ^ (μ + 1 - n)) := by
            simp_rw [Finset.mul_sum]
            conv_rhs => rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun n hn => Finset.sum_congr rfl fun i _ => ?_
            have hn_le : n ≤ μ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
            have hz : (a : ℂ) ^ μ / (a : ℂ) ^ (μ + 1 - n) = (a : ℂ) ^ ((n : ℤ) - 1) := by
              rw [← zpow_natCast (a : ℂ) μ, ← zpow_natCast (a : ℂ) (μ + 1 - n), ← zpow_sub₀ haC]
              congr 1; omega
            push_cast
            rw [← hz]
            ring
          rw [hstep1]
          have hstep2 : ((a : ℂ) ^ μ / ((μ : ℂ) + 1)) * ∑ i ∈ Finset.range a, lam ^ i *
                ∑ n ∈ Finset.range (μ + 1),
                  (Nat.choose (μ + 1) n : ℂ) * (bernoulli n : ℂ) *
                    (((Z + i : ℕ) : ℂ) ^ (μ + 1 - n) / (a : ℂ) ^ (μ + 1 - n)) =
              ((a : ℂ) ^ μ / ((μ : ℂ) + 1)) *
                ∑ i ∈ Finset.range a, lam ^ i * (((Polynomial.bernoulli (μ + 1)).eval (((Z + i : ℕ) : ℚ) / (a : ℚ)) : ℚ) : ℂ) -
                ((a : ℂ) ^ μ / ((μ : ℂ) + 1)) * ∑ i ∈ Finset.range a, lam ^ i * (bernoulli (μ + 1) : ℂ) := by
            simp_rw [hbern_q, mul_add, Finset.sum_add_distrib, mul_add]
            ring
          rw [hstep2, hadd_zero, sub_zero]
        have hY1 : ((Y : ℂ) + 1) = ((Y + 1 : ℕ) : ℂ) := by
          push_cast
          ring
        rw [hY1, heval_nat (Y + 1), heval_nat Y]
        have hshift_a : ∑ i ∈ Finset.range a,
            lam * (lam ^ i * (((Polynomial.bernoulli (μ + 1)).eval (((Y + 1 + i : ℕ) : ℚ) / (a : ℚ)) : ℚ) : ℂ)) -
            ∑ i ∈ Finset.range a,
              lam ^ i * (((Polynomial.bernoulli (μ + 1)).eval (((Y + i : ℕ) : ℚ) / (a : ℚ)) : ℚ) : ℂ) =
            ((μ : ℂ) + 1) * ((Y : ℂ) / (a : ℂ)) ^ μ := by
          have ha_split1 : Finset.range a = insert (a - 1) (Finset.range (a - 1)) := by
            ext x; simp only [Finset.mem_range, Finset.mem_insert]; omega
          have ha_split2 : Finset.range a = insert 0 (Finset.Icc 1 (a - 1)) := by
            ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
          nth_rw 1 [ha_split1]
          rw [Finset.sum_insert (by simp)]
          rw [ha_split2]
          rw [Finset.sum_insert (by simp)]
          have hcanc : ∑ i ∈ Finset.range (a - 1),
              lam * (lam ^ i * (((Polynomial.bernoulli (μ + 1)).eval (((Y + 1 + i : ℕ) : ℚ) / (a : ℚ)) : ℚ) : ℂ)) =
              ∑ j ∈ Finset.Icc 1 (a - 1),
                lam ^ j * (((Polynomial.bernoulli (μ + 1)).eval (((Y + j : ℕ) : ℚ) / (a : ℚ)) : ℚ) : ℂ) := by
            refine Finset.sum_nbij' (fun i => i + 1) (fun j => j - 1) ?_ ?_ ?_ ?_ ?_
            · intro i hi; simp only [Finset.mem_coe, Finset.mem_range, Finset.mem_Icc] at hi ⊢; omega
            · intro j hj; simp only [Finset.mem_coe, Finset.mem_Icc, Finset.mem_range] at hj ⊢; omega
            · intro i _; omega
            · intro j hj; simp only [Finset.mem_coe, Finset.mem_Icc] at hj; omega
            · intro i _
              rw [pow_succ', show Y + 1 + i = Y + (i + 1) by omega, mul_assoc]
          rw [hcanc]
          have htop : lam * (lam ^ (a - 1) *
              (((Polynomial.bernoulli (μ + 1)).eval (((Y + 1 + (a - 1) : ℕ) : ℚ) / (a : ℚ)) : ℚ) : ℂ)) =
              (((Polynomial.bernoulli (μ + 1)).eval (1 + (Y : ℚ) / (a : ℚ)) : ℚ) : ℂ) := by
            have hl : lam * lam ^ (a - 1) = lam ^ a := by rw [← pow_succ', Nat.sub_add_cancel ha]
            rw [← mul_assoc, hl, hlampow, one_mul]
            congr 1; congr 1
            have haQ : (a : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt ha
            rw [show Y + 1 + (a - 1) = a + Y by omega]
            push_cast
            field_simp [haQ]
          rw [htop]
          have hstep := congrArg (Rat.cast (K := ℂ))
            (Polynomial.bernoulli_eval_one_add (μ + 1) ((Y : ℚ) / (a : ℚ)))
          push_cast at hstep
          have hzero : lam ^ 0 * (((Polynomial.bernoulli (μ + 1)).eval (((Y + 0 : ℕ) : ℚ) / (a : ℚ)) : ℚ) : ℂ) =
              (((Polynomial.bernoulli (μ + 1)).eval ((Y : ℚ) / (a : ℚ)) : ℚ) : ℂ) := by
            simp
          rw [hzero]
          linear_combination hstep
        have haC : (a : ℂ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt ha
        calc lam * (((a : ℂ) ^ μ / ((μ : ℂ) + 1)) * ∑ i ∈ Finset.range a,
              lam ^ i * (((Polynomial.bernoulli (μ + 1)).eval (((Y + 1 + i : ℕ) : ℚ) / (a : ℚ)) : ℚ) : ℂ)) -
            ((a : ℂ) ^ μ / ((μ : ℂ) + 1)) * ∑ i ∈ Finset.range a,
              lam ^ i * (((Polynomial.bernoulli (μ + 1)).eval (((Y + i : ℕ) : ℚ) / (a : ℚ)) : ℚ) : ℂ)
            = ((a : ℂ) ^ μ / ((μ : ℂ) + 1)) * (∑ i ∈ Finset.range a,
                lam * (lam ^ i * (((Polynomial.bernoulli (μ + 1)).eval (((Y + 1 + i : ℕ) : ℚ) / (a : ℚ)) : ℚ) : ℂ)) -
                ∑ i ∈ Finset.range a,
                  lam ^ i * (((Polynomial.bernoulli (μ + 1)).eval (((Y + i : ℕ) : ℚ) / (a : ℚ)) : ℚ) : ℂ)) := by
              rw [mul_left_comm lam, Finset.mul_sum, ← mul_sub]
          _ = ((a : ℂ) ^ μ / ((μ : ℂ) + 1)) * (((μ : ℂ) + 1) * ((Y : ℂ) / (a : ℂ)) ^ μ) := by rw [hshift_a]
          _ = (Y : ℂ) ^ μ := by
              have hmu1 : (μ : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero μ
              rw [div_pow]
              field_simp [hmu1, haC]
      have hU_nat : ∀ Y : ℕ, lam * U_poly.eval ((Y : ℂ) + 1) - U_poly.eval (Y : ℂ) = (Y : ℂ) ^ μ := by
        intro Y
        have heval : ∀ z : ℂ, U_poly.eval z = universalH 1 μ lam z := by
          intro z
          rw [hU_def]
          simp only [universalH, Nat.cast_one, Polynomial.eval_finsetSum,
            Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
        rw [heval, heval]
        simpa using universalH_step 1 μ hlam1 (Y : ℂ)
      have hGU := poly_shift_diff_unique lam hlam1 G_poly U_poly (fun Y => by rw [hG_nat Y, hU_nat Y])
      have h0 := congrArg (Polynomial.eval 0) hGU
      have hG0 : G_poly.eval 0 =
          (1 / ((μ : ℂ) + 1)) * ∑ n ∈ Finset.range (μ + 1),
            (Nat.choose (μ + 1) n : ℂ) * (bernoulli n : ℂ) * (a : ℂ) ^ ((n : ℤ) - 1) *
              ∑ i ∈ Finset.Icc 1 (a - 1), (i : ℂ) ^ (μ + 1 - n) * lam ^ i := by
        rw [hG_def]
        simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_finsetSum,
          Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X, zero_add]
        apply congrArg ((1 / ((μ : ℂ) + 1)) * ·)
        refine Finset.sum_congr rfl fun n hn => ?_
        have hn_le : n ≤ μ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
        have hsplit : Finset.range a = insert 0 (Finset.Icc 1 (a - 1)) := by
          ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
        apply congrArg (((Nat.choose (μ + 1) n : ℂ) * (bernoulli n : ℂ) * (a : ℂ) ^ ((n : ℤ) - 1)) * ·)
        rw [hsplit, Finset.sum_insert (by simp)]
        simp only [pow_zero, Nat.cast_zero, zero_pow (by omega : μ + 1 - n ≠ 0), mul_zero, zero_add]
        refine Finset.sum_congr rfl fun i _ => by ring
      have hU0 : U_poly.eval 0 =
          (((-1 : ℂ) ^ μ) / (lam - 1) ^ (μ + 1)) *
            ∑ j ∈ Finset.range μ, (eulerian μ j : ℂ) * lam ^ (j + 1) := by
        rw [hU_def]
        simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_pow, Polynomial.eval_X]
        rw [Finset.sum_range_succ]
        have hz : ∑ n ∈ Finset.range μ,
            (((-1 : ℂ) ^ n / (lam - 1) ^ (n + 1)) * (Nat.choose μ n : ℂ) * eulerPoly n lam) *
              (0 : ℂ) ^ (μ - n) = 0 := by
          refine Finset.sum_eq_zero fun n hn => ?_
          have hnμ : n < μ := Finset.mem_range.mp hn
          rw [zero_pow (by omega), mul_zero]
        rw [hz, zero_add]
        simp only [Nat.sub_self, pow_zero, mul_one, Nat.choose_self, Nat.cast_one]
        rw [eulerPoly_eq_shift_sum μ hμ lam]
      rw [hG0, hU0] at h0
      rw [h0, pow_succ (-1 : ℂ) μ]
      ring
    rw [sub_eq_add_neg, hi_tail]
  exact ⟨hpart1, hpart2⟩

theorem prove_claim_8 : claim_8 := by
  intro a d k q r μ lam ha hd hgcd hk2 hka ha1 hr hlam0 hlampow hlamdpow hμ
  have hlam1 : lam ≠ 1 := fun h => hlamdpow (by simp [h])
  have hmres := tableM_isMinRes ha hd hgcd hk2 hka
  have hc7 := (prove_claim_7 a d k (tableM a d k) lam μ ha hd hgcd hk2 hka hmres hlam0 hlam1 hlampow hμ).2
  rw [hc7]
  dsimp only
  congr 1
  congr 1
  refine Finset.sum_congr rfl fun n hn => ?_
  have hn_le : n ≤ μ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
  congr 1
  let ν := μ + 1 - n
  have hbij : ∑ i ∈ Finset.Icc 1 (a - 1), ((tableM a d k i : ℂ) ^ ν) * lam ^ (tableM a d k i) =
      ∑ j ∈ Finset.Icc 1 (a - 1),
        ((((j - 1) / (k - 1) + 1 : ℕ) * a : ℂ) + (j : ℂ) * (d : ℂ)) ^ ν *
          lam ^ (((j - 1) / (k - 1) + 1) * a + j * d) := by
    refine Finset.sum_nbij' (fun i => invD a d i) (fun j => (j * d) % a) ?_ ?_ ?_ ?_ ?_
    · intro i hi; exact invD_mem_Icc ha hgcd hi
    · intro j hj
      simp only [Finset.mem_coe, Finset.mem_Icc] at hj ⊢
      have hlt : (j * d) % a < a := Nat.mod_lt _ ha
      have hpos : 1 ≤ (j * d) % a := by
        by_contra h0
        have hzero : (j * d) % a = 0 := by omega
        have hm := mul_d_invD ha hgcd j (by omega)
        rw [hzero] at hm
        simp [invD] at hm
        omega
      omega
    · intro i hi; simp only [Finset.mem_coe, Finset.mem_Icc] at hi; exact invD_mul_d ha hgcd i (by omega)
    · intro j hj; simp only [Finset.mem_coe, Finset.mem_Icc] at hj; exact mul_d_invD ha hgcd j (by omega)
    · intro i hi
      simp only [Finset.mem_coe, Finset.mem_Icc] at hi
      have hine : i ≠ 0 := by omega
      simp only [tableM, hine, ↓reduceIte]
      push_cast
      rfl
  rw [hbij]
  let Sblock : ℕ → Finset ℕ := fun s => Finset.Icc ((s - 1) * (k - 1) + 1) (s * (k - 1))
  let Rblock : Finset ℕ := Finset.Icc (q * (k - 1) + 1) (q * (k - 1) + r)
  have hk1 : 0 < k - 1 := by omega
  have hpart : Finset.Icc 1 (a - 1) = (Finset.Icc 1 q).biUnion Sblock ∪ Rblock := by
    ext j
    simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_biUnion, Sblock, Rblock]
    constructor
    · intro hj
      let s0 := (j - 1) / (k - 1) + 1
      by_cases hjq : j ≤ q * (k - 1)
      · left
        refine ⟨s0, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
        · dsimp [s0]; exact Nat.le_add_left 1 _
        · have hlt_q : (j - 1) / (k - 1) < q := by
            rw [Nat.div_lt_iff_lt_mul hk1]; omega
          dsimp [s0]; exact Nat.succ_le_of_lt hlt_q
        · have : (k - 1) * ((j - 1) / (k - 1)) ≤ j - 1 := Nat.mul_div_le _ _
          rw [mul_comm] at this
          dsimp [s0]; omega
        · have hm := Nat.div_add_mod (j - 1) (k - 1)
          have hmod := Nat.mod_lt (j - 1) hk1
          rw [mul_comm] at hm
          dsimp [s0]
          rw [Nat.add_one_mul]
          omega
      · right
        omega
    · rintro (⟨s, hs, hjs⟩ | hjr)
      · have : s * (k - 1) ≤ q * (k - 1) := Nat.mul_le_mul_right _ hs.2
        have : 1 ≤ (s - 1) * (k - 1) + 1 := by omega
        omega
      · have : 1 ≤ q * (k - 1) + 1 := by omega
        omega
  have hdisj : Disjoint ((Finset.Icc 1 q).biUnion Sblock) Rblock := by
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    simp only [Finset.mem_biUnion, Finset.mem_Icc, Sblock, Rblock] at hj1 hj2
    obtain ⟨s, hs, hjs⟩ := hj1
    have : s * (k - 1) ≤ q * (k - 1) := Nat.mul_le_mul_right _ hs.2
    omega
  have hdisj_bi : Set.PairwiseDisjoint (Finset.Icc 1 q : Set ℕ) Sblock := by
    intro s1 hs1 s2 hs2 hne
    dsimp [Function.onFun]
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    simp only [Sblock, Finset.mem_Icc] at hj1 hj2
    rcases lt_or_gt_of_ne hne with h12 | h21
    · have : s1 * (k - 1) ≤ (s2 - 1) * (k - 1) := Nat.mul_le_mul_right _ (by omega)
      omega
    · have : s2 * (k - 1) ≤ (s1 - 1) * (k - 1) := Nat.mul_le_mul_right _ (by omega)
      omega
  rw [hpart, Finset.sum_union hdisj, Finset.sum_biUnion (fun x hx y hy hxy => hdisj_bi hx hy hxy)]
  have hval_S : ∀ s ∈ Finset.Icc 1 q, ∀ j ∈ Sblock s,
      (j - 1) / (k - 1) + 1 = s := by
    intro s hs j hj
    simp only [Finset.mem_Icc, Sblock] at hs hj
    have h1 : s - 1 ≤ (j - 1) / (k - 1) := (Nat.le_div_iff_mul_le hk1).mpr (by omega)
    have h2 : (j - 1) / (k - 1) < s := (Nat.div_lt_iff_lt_mul hk1).mpr (by omega)
    omega
  have hval_R : ∀ j ∈ Rblock, (j - 1) / (k - 1) + 1 = q + 1 := by
    intro j hj
    simp only [Rblock, Finset.mem_Icc] at hj
    have h1 : q ≤ (j - 1) / (k - 1) := (Nat.le_div_iff_mul_le hk1).mpr (by omega)
    have h2 : (j - 1) / (k - 1) < q + 1 := (Nat.div_lt_iff_lt_mul hk1).mpr (by rw [Nat.add_one_mul]; omega)
    omega
  have hpow_lam : ∀ (s j : ℕ), lam ^ (s * a + j * d) = lam ^ (j * d) := by
    intro s j
    rw [pow_add, pow_mul', hlampow, one_pow, one_mul]
  have hsum_S : ∑ s ∈ Finset.Icc 1 q, ∑ j ∈ Sblock s,
      ((((j - 1) / (k - 1) + 1 : ℕ) * a : ℂ) + (j : ℂ) * (d : ℂ)) ^ ν *
        lam ^ (((j - 1) / (k - 1) + 1) * a + j * d) =
      ∑ ell ∈ Finset.range (ν + 1), (Nat.choose ν ell : ℂ) * (d : ℂ) ^ ell *
        ∑ s ∈ Finset.Icc 1 q, ((s * a : ℕ) : ℂ) ^ (ν - ell) *
          ∑ j ∈ Sblock s, lam ^ (j * d) * (j : ℂ) ^ ell := by
    have hcon : ∑ s ∈ Finset.Icc 1 q, ∑ j ∈ Sblock s,
        ((((j - 1) / (k - 1) + 1 : ℕ) * a : ℂ) + (j : ℂ) * (d : ℂ)) ^ ν *
          lam ^ (((j - 1) / (k - 1) + 1) * a + j * d) =
        ∑ s ∈ Finset.Icc 1 q, ∑ j ∈ Sblock s,
          (((s * a : ℕ) : ℂ) + (j : ℂ) * (d : ℂ)) ^ ν * lam ^ (j * d) := by
      refine Finset.sum_congr rfl fun s hs => Finset.sum_congr rfl fun j hj => ?_
      rw [hval_S s hs j hj, hpow_lam s j]
      push_cast
      rfl
    rw [hcon]
    have hexp : ∀ s ∈ Finset.Icc 1 q, ∑ j ∈ Sblock s,
        (((s * a : ℕ) : ℂ) + (j : ℂ) * (d : ℂ)) ^ ν * lam ^ (j * d) =
        ∑ ell ∈ Finset.range (ν + 1), (Nat.choose ν ell : ℂ) * (d : ℂ) ^ ell *
          (((s * a : ℕ) : ℂ) ^ (ν - ell) * ∑ j ∈ Sblock s, lam ^ (j * d) * (j : ℂ) ^ ell) := by
      intro s _
      have hcomm : ∀ j : ℕ, ((s * a : ℕ) : ℂ) + (j : ℂ) * (d : ℂ) = (j : ℂ) * (d : ℂ) + ((s * a : ℕ) : ℂ) :=
        fun j => add_comm _ _
      simp_rw [hcomm, add_pow, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ell _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_pow]
      ring
    rw [Finset.sum_congr rfl hexp, Finset.sum_comm]
    refine Finset.sum_congr rfl fun ell _ => ?_
    rw [Finset.mul_sum]
  have hsum_R : ∑ j ∈ Rblock,
      ((((j - 1) / (k - 1) + 1 : ℕ) * a : ℂ) + (j : ℂ) * (d : ℂ)) ^ ν *
        lam ^ (((j - 1) / (k - 1) + 1) * a + j * d) =
      ∑ ell ∈ Finset.range (ν + 1), (Nat.choose ν ell : ℂ) * (d : ℂ) ^ ell *
        (((q + 1 : ℂ) * (a : ℂ)) ^ (ν - ell) * ∑ j ∈ Rblock, lam ^ (j * d) * (j : ℂ) ^ ell) := by
    have hcon : ∑ j ∈ Rblock,
        ((((j - 1) / (k - 1) + 1 : ℕ) * a : ℂ) + (j : ℂ) * (d : ℂ)) ^ ν *
          lam ^ (((j - 1) / (k - 1) + 1) * a + j * d) =
        ∑ j ∈ Rblock, ((q + 1 : ℂ) * (a : ℂ) + (j : ℂ) * (d : ℂ)) ^ ν * lam ^ (j * d) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [hval_R j hj, hpow_lam (q + 1) j]
      push_cast
      rfl
    rw [hcon]
    have hcomm : ∀ j : ℕ, (q + 1 : ℂ) * (a : ℂ) + (j : ℂ) * (d : ℂ) = (j : ℂ) * (d : ℂ) + (q + 1 : ℂ) * (a : ℂ) :=
      fun j => add_comm _ _
    simp_rw [hcomm, add_pow, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ell _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_pow]
    ring
  rw [hsum_S, hsum_R, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ell _ => ?_
  rw [← mul_add]

end Audit.A2567
