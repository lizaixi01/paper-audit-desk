import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A7300

noncomputable def matSet (d : ℕ) (p : ℕ) [NeZero p] (A : Finset (ZMod p)) :
    Finset (Matrix (Fin d) (Fin d) (ZMod p)) :=
  by
    classical
    exact Finset.univ.filter (fun M => ∀ i j, M i j ∈ A)

noncomputable def distDet (d : ℕ) (p : ℕ) [NeZero p] (A : Finset (ZMod p)) : ℕ :=
  ((matSet d p A).image (fun M => M.det)).card

noncomputable def distPer (d : ℕ) (p : ℕ) [NeZero p] (A : Finset (ZMod p)) : ℕ :=
  ((matSet d p A).image (fun M => M.permanent)).card

def sumImage {p : ℕ} (a b : Finset (ZMod p)) : Finset (ZMod p) :=
  (a ×ˢ b).image (fun q => q.1 + q.2)

def productImage {p : ℕ} (a b : Finset (ZMod p)) : Finset (ZMod p) :=
  (a ×ˢ b).image (fun q => q.1 * q.2)

def sumPow {p : ℕ} (A : Finset (ZMod p)) : ℕ → Finset (ZMod p)
  | 0 => {0}
  | (d + 1) => sumImage (sumPow A d) A

def productPow {p : ℕ} (A : Finset (ZMod p)) : ℕ → Finset (ZMod p)
  | 0 => {1}
  | (d + 1) => productImage (productPow A d) A

noncomputable def logLoss (c : ℝ) (n : ℕ) : ℝ := Real.rpow (1 + Real.log (n : ℝ)) (-c)

noncomputable def detExp (d : ℕ) : ℝ :=
  3 + (1 : ℝ) / 45 - 137 / (45 * (2 : ℝ) ^ (d / 2))

noncomputable def detExpOdd (d : ℕ) : ℝ :=
  (5 : ℝ) / 2 + (1 : ℝ) / 90 - 137 / (45 * (2 : ℝ) ^ ((d + 1) / 2))

noncomputable def perExp (d : ℕ) : ℝ :=
  2 - (1 : ℝ) / 6 - (1 : ℝ) / 3 * (2 / 5 : ℝ) ^ (d - 2)

noncomputable def prodExp (d : ℕ) : ℝ :=
  (8 : ℝ) / 3 - (2 : ℝ) / 3 * (2 / 5 : ℝ) ^ (d - 1)

/-- Theorem 1.1 -/
def claim_1 : Prop :=
  (∃ scale : ℝ, 0 < scale ∧ ∃ threshold : ℕ,
    ∀ (p : ℕ) [NeZero p], Nat.Prime p → 2 < p → threshold ≤ p →
      ∀ A : Finset (ZMod p), A.card ^ 3 ≤ p ^ 2 →
        scale * Real.rpow (A.card : ℝ) ((3 : ℝ) / 2) ≤ (distDet 2 p A : ℝ)) ∧
  (∀ d : ℕ, Even d → 4 ≤ d →
    ∃ scale : ℝ, 0 < scale ∧ ∃ logc : ℝ, 0 < logc ∧ ∃ threshold : ℕ,
      ∀ (p : ℕ) [NeZero p], Nat.Prime p → 2 < p → threshold ≤ p →
        ∀ A : Finset (ZMod p),
          A.card ^ (136 * 2 ^ (d / 2) - 137) ≤ p ^ (45 * 2 ^ (d / 2)) →
            scale * Real.rpow (A.card : ℝ) (detExp d) * logLoss logc A.card ≤ (distDet d p A : ℝ))

/-- Theorem 1.2 -/
def claim_2 : Prop :=
  (∃ scale : ℝ, 0 < scale ∧ ∃ threshold : ℕ,
    ∀ (p : ℕ) [NeZero p], Nat.Prime p → 2 < p → threshold ≤ p →
      ∀ A : Finset (ZMod p), A.card ^ 7 ≤ p ^ 4 →
        scale * Real.rpow (A.card : ℝ) ((7 : ℝ) / 4) ≤ (distDet 3 p A : ℝ)) ∧
  (∀ d : ℕ, Odd d → 5 ≤ d →
    ∃ scale : ℝ, 0 < scale ∧ ∃ logc : ℝ, 0 < logc ∧ ∃ threshold : ℕ,
      ∀ (p : ℕ) [NeZero p], Nat.Prime p → 2 < p → threshold ≤ p →
        ∀ A : Finset (ZMod p),
          A.card ^ (136 * 2 ^ ((d - 1) / 2) - 137) ≤ p ^ (45 * 2 ^ ((d - 1) / 2)) →
            scale * Real.rpow (A.card : ℝ) (detExpOdd d) * logLoss logc A.card ≤ (distDet d p A : ℝ))

/-- Theorem 1.3, printed as Conjecture 1.3 -/
def claim_3 : Prop :=
  ∀ (p : ℕ) [NeZero p], Nat.Prime p → 2 < p →
    ∀ A : Finset (ZMod p),
      ∃ D0 : ℕ, ∀ d : ℕ, D0 ≤ d →
        ∃ scale : ℝ, 0 < scale ∧ ∃ logc : ℝ, 0 < logc ∧
          scale * min ((A.card : ℝ) ^ 4) (p : ℝ) * logLoss logc A.card ≤ (distDet d p A : ℝ)

/-- Theorem 1.4 -/
def claim_4 : Prop :=
  ∃ scale : ℝ, 0 < scale ∧ ∃ threshold : ℕ,
    ∀ (p : ℕ) [NeZero p], Nat.Prime p → 2 < p → threshold ≤ p →
      ∀ A : Finset (ZMod p), A.card ^ 3 ≤ p ^ 2 →
        scale * Real.rpow (A.card : ℝ) ((3 : ℝ) / 2) ≤ (distPer 2 p A : ℝ)

/-- Theorem 1.5 -/
def claim_5 : Prop :=
  ∀ d : ℕ, 3 ≤ d →
    ∃ scale : ℝ, 0 < scale ∧ ∃ threshold : ℕ,
      ∀ (p : ℕ) [NeZero p], Nat.Prime p → 2 < p → threshold ≤ p →
        ∀ A : Finset (ZMod p), A.card ^ 2 ≤ p →
          scale * Real.rpow (A.card : ℝ) (perExp d) ≤ (distPer d p A : ℝ)

/-- Lemma 2.4 -/
def claim_6 : Prop :=
  ∀ d : ℕ, Even d → 4 ≤ d →
    ∃ scale : ℝ, 0 < scale ∧ ∃ logc : ℝ, 0 < logc ∧ ∃ threshold : ℕ,
      ∀ (p : ℕ) [NeZero p], Nat.Prime p → 2 < p → threshold ≤ p →
        ∀ A : Finset (ZMod p), A.card ^ 68 ≤ p ^ 45 →
          scale * min (Real.sqrt (distDet (d - 2) p A : ℝ) * Real.rpow (A.card : ℝ) ((3 : ℝ) / 2 + (1 : ℝ) / 90)) (p : ℝ) * logLoss logc A.card
            ≤ (distDet d p A : ℝ)

/-- Lemma 2.5 -/
def claim_7 : Prop :=
  ∀ d : ℕ, Odd d → 3 ≤ d →
    ∃ scale : ℝ, 0 < scale ∧ ∃ threshold : ℕ,
      ∀ (p : ℕ) [NeZero p], Nat.Prime p → 2 < p → threshold ≤ p →
        ∀ A : Finset (ZMod p),
          scale * min (Real.sqrt (distDet (d - 1) p A : ℝ) * (A.card : ℝ)) (p : ℝ) ≤ (distDet d p A : ℝ)

/-- Lemma 3.3 -/
def claim_8 : Prop :=
  ∀ d : ℕ, 2 ≤ d →
    ∃ scale : ℝ, 0 < scale ∧ ∃ threshold : ℕ,
      ∀ (p : ℕ) [NeZero p], Nat.Prime p → 2 < p → threshold ≤ p →
        ∀ A : Finset (ZMod p), A.card ^ 2 ≤ p →
          scale * Real.rpow (A.card : ℝ) (prodExp d) ≤ ((productPow A d).card : ℝ) * ((sumPow A d).card : ℝ)

end Audit.A7300
