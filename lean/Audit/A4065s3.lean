import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4065s3

open Finset BigOperators
open scoped BigOperators

/-!
  Blind (second-version) formalization of Theorem 4.2 (label t21) of arXiv:2111.11901.

  Paper statement (source lines 676-679):
    Let t, k, s and m be positive integers with s | m and t <= 2^(s-1) - 2.
    Let F_{2^s} = {alpha_1, ..., alpha_{2^s}} be the subfield of F_{2^m} and
    eta in F_{2^m}^*. If alpha = (alpha_1, ..., alpha_{2^s}) and
    v = (v_1, ..., v_{2^s}) with
        v_i = sum_{j != i} (alpha_i - alpha_j)^(-2^(m-1))   (i = 1, ..., 2^s),
    then C_{2^(s-1), 2^s}(alpha, v, t, 2^(s-1) - t, eta) is a self-dual
    m-MDS code with m <= t.

  Here the m inside m-MDS code with m <= t is the Singleton defect of the
  code (bounded by t by Lemma lh), not the field-extension degree: the paper's
  corollary obtains an (0-)MDS code by taking eta outside the subfield, so the
  defect cannot be tied to the (positive) extension degree m.
-/

/-- Euclidean dual of a (linear) code C: vectors orthogonal to every codeword. -/
def dualCode {F N : Type*} [Fintype N] [Field F] (C : Set (N → F)) : Set (N → F) :=
  { c' | ∀ c ∈ C, ∑ i, c' i * c i = 0 }

/-- A code is self-dual when it equals its Euclidean dual. -/
def IsSelfDual {F N : Type*} [Fintype N] [Field F] (C : Set (N → F)) : Prop :=
  C = dualCode C

/-- Minimum Hamming distance of a nonzero codeword of C. -/
noncomputable def minDistance {F N : Type*} [Fintype N] [Field F] (C : Set (N → F)) : ℕ := by
  classical
  exact sInf (hammingNorm '' { c | c ∈ C ∧ c ≠ 0 })

/-- Singleton defect S(C) = n + 1 - k - d of an [n, k, d] code. -/
noncomputable def singletonDefect {F N : Type*} [Fintype N] [Field F]
    (C : Set (N → F)) (k : ℕ) : ℕ :=
  Fintype.card N + 1 - k - minDistance C

/-- C is an m-MDS code: both C and its dual have Singleton defect m. -/
noncomputable def IsMMDS {F N : Type*} [Fintype N] [Field F]
    (C : Set (N → F)) (k m : ℕ) : Prop :=
  singletonDefect C k = m ∧ singletonDefect (dualCode C) (Fintype.card N - k) = m

/-- The TGRS code C_{n,k}(alpha, v, t, h, eta): evaluations v_i * f(alpha_i) of the
    twisted polynomials f(x) = sum_{j=0}^{k-1} a_j x^j + eta * a_h * x^(k-1+t).
    The hook h is given as a Fin k (h < k). -/
def tgrsCode {F : Type*} [Field F] (n k t : ℕ) (h : Fin k)
    (α v : Fin n → F) (η : F) : Set (Fin n → F) :=
  { c | ∃ a : Fin k → F,
      ∀ i : Fin n, c i = v i * ((∑ j : Fin k, a j * (α i) ^ (j : ℕ))
        + η * a h * (α i) ^ (k - 1 + t)) }

/-- Theorem 4.2 (t21). -/
def claim_1 : Prop :=
  ∀ (t k s m : ℕ),
    (ht : 0 < t) → (hk : 0 < k) → (hs : 0 < s) → (hm : 0 < m) →
    (hdiv : s ∣ m) →
    (htbound : t ≤ 2 ^ (s - 1) - 2) →
    -- K is F_{2^m}
    ∀ (K : Type*) [Field K] [Fintype K],
      Fintype.card K = 2 ^ m →
      -- F is F_{2^s}, embedded as the subfield of K (since s | m)
      ∀ (F : Type*) [Field F] [Fintype F],
        Fintype.card F = 2 ^ s →
        ∀ (ι : F →+* K), Function.Injective ι →
        -- eta is a nonzero element of F_{2^m}
        ∀ (η : K), η ≠ 0 →
        -- the subfield is enumerated as alpha_1, ..., alpha_{2^s}
        ∀ (e : Fin (2 ^ s) ≃ F),
          let α : Fin (2 ^ s) → K := fun i => ι (e i)
          let v : Fin (2 ^ s) → K := fun i =>
            (∑ j ∈ Finset.univ.erase i, (α i - α j) ^ (-(2 ^ (m - 1) : ℤ)))
          let hfin : Fin (2 ^ (s - 1)) := ⟨2 ^ (s - 1) - t, by
            exact Nat.sub_lt (by positivity) ht⟩
          let C : Set (Fin (2 ^ s) → K) :=
            tgrsCode (2 ^ s) (2 ^ (s - 1)) t hfin α v η
          IsSelfDual C ∧ ∃ (d : ℕ), d ≤ t ∧ IsMMDS C (2 ^ (s - 1)) d

end Audit.A4065s3
