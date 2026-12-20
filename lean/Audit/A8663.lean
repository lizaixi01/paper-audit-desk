import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A8663

-- Auxiliary definitions for arXiv:1211.3128, Non-asymptotic Upper Bounds
-- for Deletion Correcting Codes, by Ankur A. Kulkarni and Negar Kiyavash.
-- Strings are List (Fin q). runs counts the number of runs of a string.
-- delSet y is the 1-deletion set D_1(y). listsOfLen q m is the finset
-- of all strings of length m over Fin q. delS s y is the s-deletion
-- set D_s(y). maxCode q s n is the size of the largest s-deletion
-- correcting code of length n over Fin q. delta is the function of
-- (19). ubound is U of (20). insNum is the insertion number of (6).
-- maxCodeIn S s is the size of the largest s-deletion correcting
-- codebook inside S. runList lists the runs of a string as pairs of
-- symbol and length. rll d y says y is a binary (d, infinity)
-- run-length limited string. hqFun is the q-ary entropy function.
-- rateFun is the asymptotic rate function of (24).

def runs {α : Type*} [DecidableEq α] : List α → ℕ
  | [] => 0
  | [_] => 1
  | a :: b :: l => (if a = b then 0 else 1) + runs (b :: l)

def delSet {q : ℕ} (y : List (Fin q)) : Finset (List (Fin q)) :=
  (Finset.range y.length).image (fun i => y.eraseIdx i)

def listsOfLen (q : ℕ) : ℕ → Finset (List (Fin q))
  | 0 => {[]}
  | m + 1 => Finset.univ.biUnion (fun a => (listsOfLen q m).image (fun l => a :: l))

noncomputable def delS {q : ℕ} (s : ℕ) (y : List (Fin q)) : Finset (List (Fin q)) :=
  @Finset.filter (List (Fin q)) (fun x => List.Sublist x y)
    (fun x => Classical.propDecidable _) (listsOfLen q (y.length - s))

noncomputable def maxCode (q s n : ℕ) : ℕ :=
  (@Finset.filter (Finset (List (Fin q)))
    (fun C => ∀ y₁ ∈ C, ∀ y₂ ∈ C, y₁ ≠ y₂ → Disjoint (delS s y₁) (delS s y₂))
    (fun C => Classical.propDecidable _) (listsOfLen q n).powerset).sup
    (fun C => C.card)

def delta (r s : ℕ) : ℕ :=
  if r > s then ∑ i ∈ Finset.range (s + 1), (r - s).choose i
  else if s = r then 1 else 0

def ubound (q s n : ℕ) : ℚ :=
  (∑ r ∈ Finset.Icc 3 (n - s),
    (q * (q - 1) ^ (r - 1) * (n - s - 1).choose (r - 1) : ℚ) /
      (delta r s + ∑ i ∈ Finset.Icc (s + r - (n - s) - 1) (min (s - 2) (r - 3)),
        delta (r - 2) i))
  + ∑ r ∈ Finset.Icc 1 2,
    (q * (q - 1) ^ (r - 1) * (n - s - 1).choose (r - 1) : ℚ)

def insNum (q s n : ℕ) : ℕ :=
  ∑ j ∈ Finset.range (s + 1), n.choose j * (q - 1) ^ j

noncomputable def maxCodeIn {q : ℕ} (S : Finset (List (Fin q))) (s : ℕ) : ℕ :=
  (@Finset.filter (Finset (List (Fin q)))
    (fun C => ∀ y₁ ∈ C, ∀ y₂ ∈ C, y₁ ≠ y₂ → Disjoint (delS s y₁) (delS s y₂))
    (fun C => Classical.propDecidable _) S.powerset).sup (fun C => C.card)

def runList {α : Type*} [DecidableEq α] : List α → List (α × ℕ)
  | [] => []
  | [a] => [(a, 1)]
  | a :: b :: l => match runList (b :: l) with
    | [] => [(a, 1)]
    | (c, k) :: t => if a = c then (c, k + 1) :: t else (a, 1) :: (c, k) :: t

def rll (d : ℕ) (y : List (Fin 2)) : Prop :=
  y ≠ [] ∧
  (∀ p ∈ runList y, p.1 = 1 → p.2 = 1) ∧
  (∀ p ∈ runList y, p.1 = 0 → d ≤ p.2) ∧
  (runList y).head?.map Prod.fst = some 0 ∧
  (runList y).getLast?.map Prod.fst = some 0

noncomputable def rllSet (n d : ℕ) : Finset (List (Fin 2)) :=
  @Finset.filter (List (Fin 2)) (rll d)
    (fun y => Classical.propDecidable _) (listsOfLen 2 n)

noncomputable def hqFun (q : ℕ) (x : ℝ) : ℝ :=
  -x * Real.log x / Real.log q - (1 - x) * Real.log (1 - x) / Real.log q
    + x * Real.log (q - 1) / Real.log q

noncomputable def rateN (q : ℕ) (ρ τ : ℝ) : ℝ := (1 - τ) * hqFun q (ρ / (1 - τ))

noncomputable def rateD (q : ℕ) (ρ τ : ℝ) : ℝ :=
  sSup {((ρ - μ) * hqFun 2 (min (μ / (ρ - μ)) (1 / 2)) / Real.log 2) |
    (μ : ℝ) (_ : μ ∈ Set.Icc (max (2 * τ + ρ - 1) 0) (min τ ρ))}

noncomputable def rateBound (q : ℕ) (τ : ℝ) : ℝ :=
  sSup {rateN q ρ τ - rateD q ρ τ | (ρ : ℝ) (_ : ρ ∈ Set.Icc 0 (1 - τ))}

noncomputable def rateSeq (q : ℕ) (τ : ℝ) (n : ℕ) : ℝ :=
  (1 / (n : ℝ)) * Real.log (maxCode q ⌊τ * n⌋₊ n : ℝ) / Real.log q

-- Theorem 3.1, the main theorem: the optimal q-ary single-deletion
-- correcting code of length n has size at most (q^n - q) / ((q-1)(n-1)).
-- Stated for every codebook C with pairwise disjoint 1-deletion sets.
def claim_1 : Prop :=
  ∀ q n : ℕ, 2 ≤ q → 2 ≤ n → ∀ C : Finset (List (Fin q)),
    (∀ y ∈ C, y.length = n) →
    (∀ y₁ ∈ C, ∀ y₂ ∈ C, y₁ ≠ y₂ → Disjoint (delSet y₁) (delSet y₂)) →
    (C.card : ℚ) ≤ (q ^ n - q) / ((q - 1) * (n - 1))

-- Corollary 3.2: binary optimal single-deletion codes are
-- asymptotically 2^n / n, and q-ary ones satisfy the limsup bound 1.
-- The paper writes f ~ g for lim f(n)/g(n) = 1 and f ≲ g for the
-- limsup of f(n)/g(n) at most 1.
def claim_2 : Prop :=
  Asymptotics.IsEquivalent Filter.atTop
      (fun n : ℕ => (maxCode 2 1 n : ℝ)) (fun n : ℕ => (2 : ℝ) ^ n / n)
    ∧ ∀ q : ℕ, 2 ≤ q →
      Filter.limsup (fun n : ℕ => (maxCode q 1 n : ℝ) / ((q : ℝ) ^ n / ((q - 1) * n)))
        Filter.atTop ≤ 1

-- Theorem 4.1: the optimal s-deletion correcting code satisfies the
-- fractional transversal bound with weights 1 / |D_s(x)|.
def claim_3 : Prop :=
  ∀ q s n : ℕ, 2 ≤ q → s < n →
    (maxCode q s n : ℚ) ≤ ∑ x ∈ listsOfLen q (n - s), (1 : ℚ) / (delS s x).card

-- Corollary 4.2: the optimal s-deletion correcting code is at most
-- U_{q,s,n} of (20), for n > 2s.
def claim_4 : Prop :=
  ∀ q s n : ℕ, 2 ≤ q → 2 * s < n → (maxCode q s n : ℚ) ≤ ubound q s n

-- Theorem 4.3: U_{q,s,n} is asymptotically equal to the transversal
-- sum and to s! q^n / ((q-1)^s n^s).
def claim_5 : Prop :=
  ∀ q s : ℕ, 2 ≤ q →
    Asymptotics.IsEquivalent Filter.atTop
      (fun n : ℕ => (ubound q s n : ℝ))
      (fun n : ℕ => ∑ x ∈ listsOfLen q (n - s), (1 : ℝ) / (delS s x).card)
    ∧ Asymptotics.IsEquivalent Filter.atTop
      (fun n : ℕ => (ubound q s n : ℝ))
      (fun n : ℕ => (Nat.factorial s : ℝ) * (q : ℝ) ^ n / ((q - 1) ^ s * n ^ s))

-- Theorem 4.4: the bound on the asymptotic rate function R_q(τ).
-- For tau in [0, 1/2) the bound is the max over rho of N - D, and
-- for tau in [1/2, 1] it is 1 - tau. The limit in (24) is
-- stated through Filter.Tendsto, since the paper takes its existence
-- as given.
def claim_6 : Prop :=
  (∀ q : ℕ, 2 ≤ q → ∀ τ : ℝ, 0 ≤ τ → τ < 1 / 2 →
    ∀ L : ℝ, Filter.Tendsto (rateSeq q τ) Filter.atTop (nhds L) → L ≤ rateBound q τ)
  ∧ ∀ q : ℕ, 2 ≤ q → ∀ τ : ℝ, 1 / 2 ≤ τ → τ ≤ 1 →
    ∀ L : ℝ, Filter.Tendsto (rateSeq q τ) Filter.atTop (nhds L) → L ≤ 1 - τ

-- Theorem 5.1: bounds on the optimal s-deletion correcting codebook
-- for a constrained source S of strings of length n. The lower
-- bound uses the insertion number iota of (6).
def claim_7 : Prop :=
  ∀ q s n : ℕ, 2 ≤ q → s < n → ∀ S : Finset (List (Fin q)),
    (∀ y ∈ S, y.length = n) →
    (S.card : ℚ) / ((n + s - 1).choose s * insNum q s n) ≤ (maxCodeIn S s : ℚ)
      ∧ (maxCodeIn S s : ℚ) ≤
        ∑ x ∈ S.biUnion (delS s), (1 : ℚ) / (delS s x).card

-- Theorem 5.2: the bound on the optimal codebook for the
-- (d, infinity) run-length limited source, with the two sums of (27).
def claim_8 : Prop :=
  ∀ n d : ℕ, 1 < d → d ≤ n →
    (maxCodeIn (rllSet n d) 1 : ℚ) ≤
      (∑ r ∈ Finset.Icc 0 ((n - 1 - d) / (d + 1)),
        ((n - 2 - r - (d - 1) * (r + 1)).choose r : ℚ) / (2 * r + 1))
      + ∑ r ∈ Finset.Icc 1 ((n - d) / (d + 1)),
        (((r + 1) * (n - 2 - r - (d - 1) * (r + 1)).choose (r - 1) : ℚ) / (2 * r + 1))

end Audit.A8663
