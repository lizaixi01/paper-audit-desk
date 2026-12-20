import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Nat.Sqrt

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A8702

open Filter Topology
open scoped Classical

abbrev ChainMap (n : ℕ) := Fin n → Fin n

noncomputable def allO (n : ℕ) : Finset (ChainMap n) :=
  Finset.univ.filter (fun f => Monotone f)

noncomputable def allC (n : ℕ) : Finset (ChainMap n) :=
  (allO n).filter (fun f => ∀ i, f i ≤ i)

def joined {n : ℕ} (f : ChainMap n) (i j : Fin n) : Prop :=
  ∃ r s : ℕ, 0 < r ∧ 0 < s ∧ (f^[r]) i = (f^[s]) j

def claim_1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ f ∈ allO n,
    (∀ i, ∃! j, joined f i j ∧ f j = j) ∧
    (∀ i r, 0 < r → (f^[r]) i = i → f i = i) ∧
    ∀ i a b c, joined f i a → joined f i c → a ≤ b → b ≤ c → joined f i b

noncomputable def mapRank {n : ℕ} (f : ChainMap n) : ℕ :=
  (Finset.univ.image f).card

noncomputable def fixedCount {n : ℕ} (f : ChainMap n) : ℕ :=
  (Finset.univ.filter (fun i => f i = i)).card

noncomputable def avg26 {ι : Type} (s : Finset ι) (g : ι → ℝ) : ℝ :=
  (∑ i ∈ s, g i) / (s.card : ℝ)

def claim_2 : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    let μ := avg26 (allO n) (fun f => mapRank f)
    μ = (n : ℝ)^2 / (2*n-1) ∧
    Real.sqrt (avg26 (allO n) (fun f => ((mapRank f : ℝ) - μ)^2)) =
      Real.sqrt (((n : ℝ)-1)/2) * n / (2*n-1)

noncomputable def tupleMean (k n : ℕ) : ℝ :=
  let choices : Finset (Fin k → ChainMap n) :=
    Finset.univ.filter (fun g => ∀ i, g i ∈ allO n)
  avg26 choices fun g =>
    let f := (List.ofFn g).foldl (fun acc h => h ∘ acc) (id : ChainMap n)
    (mapRank f : ℝ) / n

def claim_3 : Prop :=
  ∀ k : ℕ, 1 ≤ k → Tendsto (tupleMean k) atTop (𝓝 (1 / (1 + (k : ℝ))))

noncomputable def meanComp (S : (n : ℕ) → Finset (ChainMap n)) (n : ℕ) : ℝ :=
  avg26 (S n) fun f => fixedCount f

def claim_4 : Prop :=
  (∀ n : ℕ, 1 ≤ n → meanComp allO n = (4 : ℝ)^(n-1) / (Nat.choose (2*n-1) (n-1) : ℝ)) ∧
  Tendsto (fun n : ℕ => meanComp allO n - Real.sqrt (n * Real.pi) / 2) atTop (𝓝 0)

noncomputable def num26 (S : (n : ℕ) → Finset (ChainMap n)) (n k : ℕ) : ℕ :=
  ((S n).filter (fun f => fixedCount f = k)).card

noncomputable def prob26 (S : (n : ℕ) → Finset (ChainMap n)) (n k : ℕ) : ℝ :=
  (num26 S n k : ℝ) / (S n).card

def claim_5 : Prop :=
  ∀ n : ℕ, 1 ≤ n → prob26 allO n 1 = 2 / ((n : ℝ) + 1)

def cat26 (n : ℕ) : ℕ := Nat.choose (2*n) n / (n+1)

def claim_6 : Prop := ∀ n : ℕ, 1 ≤ n → (allC n).card = cat26 n

def claim_7 : Prop :=
  (∀ n : ℕ, 1 ≤ n →
    prob26 allC n 1 = (cat26 (n-1) : ℝ) / cat26 n ∧
    prob26 allC n 1 = ((n : ℝ)+1) / (2*(2*n-1)) ∧
    prob26 allC (n+1) 1 < prob26 allC n 1) ∧
  Tendsto (fun n => prob26 allC n 1) atTop (𝓝 (1/4))

def claim_8 : Prop :=
  ∀ n : ℕ, 1 ≤ n → meanComp allC n = 3 * (n : ℝ) / (n+2)

def claim_9 : Prop :=
  ∀ n k : ℕ, 1 ≤ k → k ≤ n →
    (num26 allC n k : ℝ) = (k : ℝ) / (2*(n:ℝ)-k) * (Nat.choose (2*n-k) n : ℝ)

noncomputable def falling26 (n k : ℕ) : ℝ :=
  ∏ j ∈ Finset.range (k-1), ((n:ℝ)-(j+1:ℕ))

noncomputable def mass26 (k : ℕ) : ℝ := k / (2 : ℝ)^(k+1)

noncomputable def moment26 (n r : ℕ) : ℝ :=
  avg26 (allC n) fun f => (fixedCount f : ℝ)^r

def claim_10 : Prop :=
  (∀ n k : ℕ, 1 ≤ k → k ≤ n →
    prob26 allC n k = k * ((n:ℝ)+1) * falling26 n k /
      (2 * ∏ j ∈ Finset.range k, (2*(n:ℝ)-(j+1:ℕ)))) ∧
  (∀ k : ℕ, Tendsto (fun n => prob26 allC n k) atTop (𝓝 (mass26 k))) ∧
  (∀ r : ℕ, ∃ m : ℝ, HasSum (fun k : ℕ => mass26 k * (k:ℝ)^r) m ∧
    Tendsto (fun n => moment26 n r) atTop (𝓝 m)) ∧
  HasSum mass26 1 ∧
  Tendsto (meanComp allC) atTop (𝓝 3) ∧
  Tendsto (fun n => moment26 n 2 - (meanComp allC n)^2) atTop (𝓝 2) ∧
  (∀ n : ℕ, 1 < n → prob26 allC n 1 = prob26 allC n 2 ∧
    ∀ k : ℕ, 2 ≤ k → k < n → prob26 allC n (k+1) < prob26 allC n k) ∧
  mass26 1 = mass26 2 ∧ ∀ k : ℕ, 2 ≤ k → mass26 (k+1) < mass26 k

def claim_11 : Prop :=
  ∀ n : ℕ, 2 < n →
    (∀ k : ℕ, 1 ≤ k → k ≤ 3 → mass26 k < prob26 allC n k) ∧
    (∀ k : ℕ, 4 ≤ k → prob26 allC n k < mass26 k)

def lowerMode (n : ℕ) := (Nat.sqrt (1+2*n) - 1) / 2

def ties26 (n : ℕ) : Prop := ∃ j : ℕ, j^2 = 1+2*n

def mode26 (n k : ℕ) : Prop :=
  1 ≤ k ∧ k ≤ n ∧ ∀ j : ℕ, 1 ≤ j → j ≤ n → prob26 allO n j ≤ prob26 allO n k

def claim_12 : Prop :=
  (∀ n k : ℕ, 1 ≤ k → k ≤ n →
    prob26 allO n k = 2 * (k:ℝ) * falling26 n k /
      (∏ j ∈ Finset.range k, ((n:ℝ)+(j+1:ℕ)))) ∧
  (∀ n : ℕ, 1 ≤ n →
    mode26 n (lowerMode n) ∧
    (∀ k, mode26 n k ↔ k = lowerMode n ∨ (ties26 n ∧ k = lowerMode n + 1)) ∧
    (∀ k : ℕ, 1 ≤ k → k < lowerMode n → prob26 allO n k ≤ prob26 allO n (k+1)) ∧
    (∀ k : ℕ, lowerMode n ≤ k → k < n → prob26 allO n (k+1) ≤ prob26 allO n k) ∧
    (∀ k : ℕ, 1 ≤ k → k ≤ n → prob26 allO n n ≤ prob26 allO n k)) ∧
  (∀ k : ℕ, 1 ≤ k → Tendsto (fun n : ℕ => prob26 allO n k / (2 * (k:ℝ) / n)) atTop (𝓝 1))

def claim_13 : Prop :=
  ∀ n k : ℕ, 1 ≤ k → k ≤ n-1 →
    (num26 allO n (k+1) : ℤ) =
      (num26 allO (n+1) k : ℤ) - 2 * (num26 allO n k : ℤ) - (num26 allO n (k-1) : ℤ)

noncomputable def idem26 (n : ℕ) : ℕ :=
  ((allC n).filter (fun f => ∀ x, f (f x) = f x)).card

def claim_14 : Prop :=
  (∀ n : ℕ, 1 ≤ n → idem26 n = 2^(n-1)) ∧
  Tendsto (fun n : ℕ => ((idem26 n : ℝ) / (allC n).card) /
    (Real.sqrt (Real.pi * n) * ((n : ℝ)+1) / (2:ℝ)^(n+1))) atTop (𝓝 1)

end Audit.A8702
