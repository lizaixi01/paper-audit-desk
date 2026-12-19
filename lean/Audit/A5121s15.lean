import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A5121s15

def encode {F : Type} [Field F] {n k : ℕ} (c : Fin n → Fin k → F) (x : Fin k → F) : Fin n → F :=
  fun i => ∑ j : Fin k, c i j * x j

def codeWeight {F : Type} [Field F] [DecidableEq F] {n k : ℕ}
    (c : Fin n → Fin k → F) (x : Fin k → F) : ℕ :=
  (Finset.univ.filter (fun i : Fin n => encode c x i ≠ 0)).card

def HasMinLocality {F : Type} [Field F] {n k : ℕ}
    (c : Fin n → Fin k → F) (i : Fin n) (r : ℕ) : Prop :=
  (∃ R : Finset (Fin n), i ∉ R ∧ R.card = r ∧
    ∃ lam : Fin n → F, c i = ∑ j ∈ R, lam j • c j) ∧
  (∀ R : Finset (Fin n), i ∉ R → R.card < r →
    ¬ ∃ lam : Fin n → F, c i = ∑ j ∈ R, lam j • c j)

/-- Theorem 17 (pp. 4 and 13) of arXiv:1106.3625v1:
Let n, k, r, and d >= 2 be positive integers. Let q > k * n^k be a prime power.
Suppose (r + 1) divides n and n - k = ceil(k / r) + d - 2;
then there exists an [n, k, d]_q linear code where all symbols have locality r
(by Definition 2, minimum recovery-set size equals r). -/
def claim_1 : Prop :=
  ∀ (n k r d : ℕ),
    0 < n → 0 < k → 0 < r → 2 ≤ d →
    (r + 1) ∣ n →
    n + 2 = k + (k + r - 1) / r + d →
    ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F],
      k * n ^ k < Fintype.card F →
      ∃ c : Fin n → Fin k → F,
        (∀ x : Fin k → F, encode c x = 0 → x = 0) ∧
        (∀ x : Fin k → F, x ≠ 0 → d ≤ codeWeight c x) ∧
        (∃ x : Fin k → F, x ≠ 0 ∧ codeWeight c x = d) ∧
        (∀ i : Fin n, HasMinLocality c i r)

end Audit.A5121s15
