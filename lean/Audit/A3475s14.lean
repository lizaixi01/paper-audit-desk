import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3475s14

def cDiffPN (K : Type*) [Field K] [Fintype K] (Fpoly : K → K) (c : K) : Prop :=
  ∀ a b : K, ∃! x : K, Fpoly (x + a) - c * Fpoly x = b

def claim_1 : Prop :=
  ∀ (p : ℕ) (m n : ℕ) (hm : 0 < m) (hn : 0 < n)
  (K : Type*) [Field K] [Fintype K] [CharP K p]
  (F : Type*) [Field F] [Fintype F] [CharP F p]
  [Algebra F K] [Fact (Nat.Prime p)],
  let q := p ^ m
  Fintype.card F = q →
  Fintype.card K = q ^ n →
  ∀ (g : Polynomial K) (u : F),
    u ≠ 0 →
    (∀ y : F, ∃! x : F, g.eval (algebraMap F K x) = algebraMap F K y) →
    (∀ c : F, c ≠ 1 → cDiffPN K (fun x => (algebraMap F K u) * (x ^ q - x) + g.eval (algebraMap F K (Algebra.trace F K x))) (algebraMap F K c)) ↔
    ¬ p ∣ n

end Audit.A3475s14
