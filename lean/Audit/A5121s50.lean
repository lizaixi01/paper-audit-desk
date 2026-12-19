import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A5121s50

def encode {F : Type} [Field F] {n k : ℕ} (c : Fin n → Fin k → F) (x : Fin k → F) : Fin n → F :=
  fun i => ∑ j : Fin k, c i j * x j

def codeWeight {F : Type} [Field F] [DecidableEq F] {n k : ℕ}
    (c : Fin n → Fin k → F) (x : Fin k → F) : ℕ :=
  (Finset.univ.filter (fun i : Fin n => encode c x i ≠ 0)).card

def HasLocalityAtMost {F : Type} [Field F] {n k : ℕ}
    (c : Fin n → Fin k → F) (i : Fin n) (r : ℕ) : Prop :=
  ∃ R : Finset (Fin n), i ∉ R ∧ R.card ≤ r ∧
    ∃ lam : Fin n → F, c i = ∑ j ∈ R, lam j • c j

def IsRDCode {F : Type} [Field F] [DecidableEq F] {n k : ℕ}
    (c : Fin n → Fin k → F) (r d : ℕ) : Prop :=
  (∀ x : Fin k → F, x ≠ 0 → d ≤ codeWeight c x) ∧
  (∃ x : Fin k → F, x ≠ 0 ∧ codeWeight c x = d) ∧
  ∃ I : Finset (Fin n),
    Submodule.span F (c '' (I : Set (Fin n))) = ⊤ ∧
    ∀ i ∈ I, HasLocalityAtMost c i r

/-- Introduction, increasing the dimension of a code attaining (2) (p. 2) of
arXiv:1106.3625v1: for any [n, k, d]_q (r, d)-code attaining
n - k = ceil(k / r) + d - 2 with r not dividing k, one can improve the code by
increasing its dimension while keeping the (r, d)-property and the redundancy
n - k intact. -/
def claim_1 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (n k r d : ℕ),
    0 < r → 0 < k → 2 ≤ d → k ≤ n →
    ¬ (r ∣ k) →
    n + 2 = k + (k + r - 1) / r + d →
    (∃ c : Fin n → Fin k → F, IsRDCode c r d) →
    ∃ (n' k' : ℕ),
      k < k' ∧ k' ≤ n' ∧ n' - k' = n - k ∧
      ∃ c' : Fin n' → Fin k' → F, IsRDCode c' r d

end Audit.A5121s50
