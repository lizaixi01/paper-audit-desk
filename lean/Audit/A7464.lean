import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A7464

/-- 两个置换 k-相交：存在 k 个互异的点使它们取值相同 -/
def piKIntersect (n k : ℕ) (σ τ : Equiv.Perm (Fin n)) : Prop :=
  ∃ s : Finset (Fin n), s.card = k ∧ ∀ i ∈ s, σ i = τ i

/-- 置换族 I 是 k-相交族 -/
def piKIntersecting (n k : ℕ) (I : Finset (Equiv.Perm (Fin n))) : Prop :=
  ∀ σ ∈ I, ∀ τ ∈ I, piKIntersect n k σ τ

/-- 置换族 I、J 是 k-交叉相交族 -/
def piKCrossIntersecting (n k : ℕ) (I J : Finset (Equiv.Perm (Fin n))) : Prop :=
  ∀ σ ∈ I, ∀ τ ∈ J, piKIntersect n k σ τ

/-- k-coset：固定 k 个互异定义域点与 k 个互异值域点所确定的置换集合 -/
def piIsKCoset (n k : ℕ) (I : Finset (Equiv.Perm (Fin n))) : Prop :=
  ∃ (f g : Fin k → Fin n),
    Function.Injective f ∧ Function.Injective g ∧
    I = Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => ∀ t, σ (f t) = g t)

/-- Theorem (one-intersecting) -/
def claim_1 : Prop :=
  ∀ (n : ℕ) (I : Finset (Equiv.Perm (Fin n))),
    piKIntersecting n 1 I → I.card ≤ Nat.factorial (n - 1)

/-- Theorem (thm:final-result) -/
def claim_2 : Prop :=
  ∀ (k : ℕ), ∃ N : ℕ, ∀ (n : ℕ), N ≤ n →
    ∀ (I : Finset (Equiv.Perm (Fin n))),
      piKIntersecting n k I →
        I.card ≤ Nat.factorial (n - k) ∧
        (I.card = Nat.factorial (n - k) ↔ piIsKCoset n k I)

/-- Theorem (thm:X-main) -/
def claim_3 : Prop :=
  ∀ (k : ℕ), ∃ N : ℕ, ∀ (n : ℕ), N ≤ n →
    ∀ (I J : Finset (Equiv.Perm (Fin n))),
      piKCrossIntersecting n k I J →
        I.card * J.card ≤ (Nat.factorial (n - k)) ^ 2 ∧
        (I.card * J.card = (Nat.factorial (n - k)) ^ 2 ↔
          I = J ∧ piIsKCoset n k I)

/-- Theorem (main-theorem) -/
def claim_4 : Prop :=
  ∀ (k : ℕ), ∃ N : ℕ, ∀ (n : ℕ), N ≤ n →
    (∀ (I : Finset (Equiv.Perm (Fin n))),
      piKIntersecting n k I → I.card ≤ Nat.factorial (n - k)) ∧
    (∀ (I J : Finset (Equiv.Perm (Fin n))),
      piKCrossIntersecting n k I J →
        I.card * J.card ≤ (Nat.factorial (n - k)) ^ 2)

end Audit.A7464
