import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3424s14

/-- Hamming weight of a vector: the number of nonzero coordinates. -/
noncomputable def hammingWeight {F : Type*} [Zero F] {n : ℕ} (c : Fin n → F) : ℕ :=
  Set.ncard {i : Fin n | c i ≠ 0}

/-- Evaluation of the polynomial coded by a vector at a point of an extension ring. -/
noncomputable def evalAt {F : Type*} [CommRing F] {E : Type*} [CommRing E]
    (ι : F →+* E) {n : ℕ} (β : E) (c : Fin n → F) : E :=
  ∑ i : Fin n, ι (c i) * β ^ (i : ℕ)

/-- The set of vectors whose polynomial vanishes at 1 and at α^i for 1 ≤ i ≤ δ-1,
i.e. the codewords of the primitive BCH code with design distance δ. -/
noncomputable def bchTildeSet {F : Type*} [CommRing F] {E : Type*} [CommRing E]
    (ι : F →+* E) (n δ : ℕ) (α : E) : Set (Fin n → F) :=
  {c | evalAt ι 1 c = 0 ∧ ∀ i ∈ Finset.Ico 1 δ, evalAt ι (α ^ i) c = 0}

/-- The cyclic code of length n with generator polynomial (x-1)·lcm(m₁(x),…,m_{δ-1}(x)). -/
noncomputable def bchTilde {F : Type*} [CommRing F] {E : Type*} [CommRing E]
    (ι : F →+* E) (n δ : ℕ) (α : E) : Submodule F (Fin n → F) :=
  Submodule.span F (bchTildeSet ι n δ α)

/-- Minimum nonzero Hamming weight in a linear code. -/
noncomputable def minWeight {F : Type*} [CommRing F] {n : ℕ}
    (C : Submodule F (Fin n → F)) : ℕ :=
  sInf {w | ∃ c ∈ C, c ≠ 0 ∧ hammingWeight c = w}

/-- Maximum nonzero Hamming weight in a linear code. -/
noncomputable def maxWeight {F : Type*} [CommRing F] {n : ℕ}
    (C : Submodule F (Fin n → F)) : ℕ :=
  sSup {w | ∃ c ∈ C, c ≠ 0 ∧ hammingWeight c = w}

/-- The secret sharing inequality w_min / w_max > (q-1)/q. -/
noncomputable def sssIneq {F : Type*} [CommRing F] {n : ℕ}
    (C : Submodule F (Fin n → F)) (q : ℕ) : Prop :=
  (minWeight C : ℚ) / (maxWeight C : ℚ) > ((q : ℚ) - 1) / (q : ℚ)

def claim_1 : Prop :=
  ∀ (F : Type) [Fintype F] [Field F] (p k : ℕ),
    Nat.Prime p →
    Fintype.card F = p ^ k →
    ∀ m : ℕ, 5 ≤ m →
    ∀ (E : Type) [Fintype E] [Field E],
      Fintype.card E = (Fintype.card F) ^ m →
      ∀ (ι : F →+* E) (α : E),
        (∀ x : E, x ≠ 0 → ∃ i : ℕ, α ^ i = x) →
        let q := Fintype.card F
        let n := q ^ m - 1
        let δ₂ := (q - 1) * q ^ (m - 1) - 1 - q ^ ((m - 1) / 2)
        let δ₃ := (q - 1) * q ^ (m - 1) - 1 - q ^ ((m + 1) / 2)
        2 ≤ δ₂ ∧ δ₂ < n ∧ 2 ≤ δ₃ ∧ δ₃ < n →
        sssIneq (bchTilde ι n δ₂ α) q ∧ sssIneq (bchTilde ι n δ₃ α) q

end Audit.A3424s14
