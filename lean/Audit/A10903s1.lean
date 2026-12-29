import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10903s1

open scoped Classical

noncomputable def mcTrim {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (E : Finset (Fin m × Fin n)) (i : Fin m) (j : Fin n) : ℝ :=
  if (i, j) ∈ E ∧
     (E.filter (fun e => e.1 = i)).card * m ≤ 2 * E.card ∧
     (E.filter (fun e => e.2 = j)).card * n ≤ 2 * E.card
  then M i j else 0

def mcSvd {m n : ℕ} (A : Fin m → Fin n → ℝ) (s : Fin n → ℝ)
    (X : Fin n → Fin m → ℝ) (Y : Fin n → Fin n → ℝ) : Prop :=
  Antitone s ∧ (∀ a, 0 ≤ s a) ∧
  (∀ a b, (∑ i, X a i * X b i) = if a = b then 1 else 0) ∧
  (∀ a b, (∑ j, Y a j * Y b j) = if a = b then 1 else 0) ∧
  ∀ i j, A i j = ∑ a, s a * X a i * Y a j

noncomputable def mcEstimate {m n : ℕ} (r k : ℕ) (s : Fin n → ℝ)
    (X : Fin n → Fin m → ℝ) (Y : Fin n → Fin n → ℝ) (i : Fin m) (j : Fin n) : ℝ :=
  ((m : ℝ) * n / k) * ∑ a : Fin n with a.val < r, s a * X a i * Y a j

-- [REPAIR] SAFE_GENERALIZATION: the estimate must hold for every choice at a singular value tie, as in the operator norm argument of Section 3.
def mcGood {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (r : ℕ) (B C : ℝ) (E : Finset (Fin m × Fin n)) : Prop :=
  ∀ (s : Fin n → ℝ) (X : Fin n → Fin m → ℝ) (Y : Fin n → Fin n → ℝ),
    mcSvd (mcTrim M E) s X Y →
    (∑ i, ∑ j, (M i j - mcEstimate r E.card s X Y i j) ^ 2) /
      ((m : ℝ) * n * B ^ 2) ≤
    C * ((m : ℝ) / n) ^ ((3 : ℝ) / 2) * r * n / E.card

-- [REPAIR] IMPLICIT_GUARD: n, the observation count and the entry bound are positive for the denominators in (7). Section 2 assumes m ≥ n.
-- [REPAIR] SAFE_GENERALIZATION: all choices of ordered singular vectors are included in the same success event.
def claim_1 : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (m n r k : ℕ) (M : Matrix (Fin m) (Fin n) ℝ) (B : ℝ),
    0 < n → n ≤ m → 0 < k → k ≤ m * n → 0 < B →
    M.rank = r → (∀ i j, |M i j| ≤ B) →
    let samples := Finset.powersetCard k (Finset.univ : Finset (Fin m × Fin n))
    1 - 1 / (n : ℝ) ^ 3 <
      ((samples.filter (mcGood M r B C)).card : ℝ) / samples.card

end Audit.A10903s1
