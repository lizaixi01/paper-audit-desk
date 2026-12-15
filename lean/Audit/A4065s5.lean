import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4065s5

-- Evaluation of a (k,t,h,eta)-twisted polynomial at a point x.
-- f(x) = sum_{i=0}^{k-1} a_i x^i + eta * a_h * x^(k-1+t).
def twistEval {F : Type} [Field F] (k t h : ℕ) (η : F) (a : Fin k → F) (x : F) : F :=
  (∑ i : Fin k, a i * x ^ (i : ℕ))
    + η * (if hh : h < k then a ⟨h, hh⟩ else 0) * x ^ (k - 1 + t)

-- The twisted generalized Reed-Solomon code C_{k,n}(alpha, v, t, h, eta)
-- as the set of its codewords in F^n.
def tgrsCode {F : Type} [Field F] (n k t h : ℕ) (η : F)
    (α : Fin n → F) (v : Fin n → F) : Set (Fin n → F) :=
  {c | ∃ a : Fin k → F, ∀ i : Fin n, c i = v i * twistEval k t h η a (α i)}

-- Euclidean inner product on F^n.
def vecDot {F : Type} [CommRing F] {n : ℕ} (x y : Fin n → F) : F :=
  ∑ i : Fin n, x i * y i

-- The Euclidean dual of a code.
def dualCode {F : Type} [CommRing F] {n : ℕ} (C : Set (Fin n → F)) : Set (Fin n → F) :=
  {w | ∀ c ∈ C, vecDot w c = 0}

-- A code is self-dual when it equals its Euclidean dual.
def selfDualCode {F : Type} [CommRing F] {n : ℕ} (C : Set (Fin n → F)) : Prop :=
  C = dualCode C

-- Hamming weight of a vector.
def hamWeight {F : Type} [DecidableEq F] [Zero F] {n : ℕ} (c : Fin n → F) : ℕ :=
  (Finset.univ.filter (fun i => c i ≠ 0)).card

-- Minimum Hamming weight among the nonzero words of a code.
noncomputable def minDist {F : Type} [DecidableEq F] [Zero F] {n : ℕ}
    (C : Set (Fin n → F)) : ℕ :=
  sInf (hamWeight '' {c | c ∈ C ∧ c ≠ 0})

-- Singleton defect n + 1 - k - d of a code of length n and dimension k.
noncomputable def singletonDefect {F : Type} [DecidableEq F] [Zero F] {n : ℕ}
    (k : ℕ) (C : Set (Fin n → F)) : ℕ :=
  n + 1 - k - minDist C

-- C is an m-MDS code: both C and its dual have Singleton defect m.
noncomputable def isMMDS {F : Type} [DecidableEq F] [Field F] {n : ℕ}
    (m k : ℕ) (C : Set (Fin n → F)) : Prop :=
  singletonDefect k C = m ∧ singletonDefect (n - k) (dualCode C) = m

-- Theorem 4.6 (tp) of arXiv:2111.11901.
def claim_1 : Prop :=
  ∀ (p : ℕ), Nat.Prime p → p ≠ 2 →
  ∀ (t s m : ℕ), 0 < t → 0 < s → 0 < m → 2 * s ∣ m →
  ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] [CharP F p],
    Fintype.card F = p ^ m →
  ∀ (K : Type) [Field K] [Fintype K] [DecidableEq K] [CharP K p],
    Fintype.card K = p ^ s →
  ∀ (emb : K →+* F),
  ∀ (β : F), β ≠ 0 → (∀ a : K, emb a ≠ β) →
  let η : F := -2 * β⁻¹
  let n : ℕ := p ^ s - 1
  let k : ℕ := (p ^ s - 1) / 2
  let h : ℕ := k - 1
  ∀ (α : Fin n → F),
    Set.range α = {x | ∃ a : K, a ≠ 0 ∧ x = β + emb a} →
    Function.Injective α →
  ∀ (v : Fin n → F), (∀ i : Fin n, v i ^ 2 = (α i)⁻¹) →
    let C : Set (Fin n → F) := tgrsCode n k 1 h η α v
    selfDualCode C ∧ ∃ d : ℕ, d ≤ t ∧ isMMDS d k C

end Audit.A4065s5
