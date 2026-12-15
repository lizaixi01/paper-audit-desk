import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3806s9

def PrimePower (q : ℕ) : Prop :=
  ∃ p e : ℕ, Nat.Prime p ∧ e ≠ 0 ∧ q = p ^ e

def full_rank {F : Type*} [Field F] {n k : ℕ}
    (C : Fin n → (Fin k → F)) : Prop :=
  Module.rank F (Submodule.span F (Set.range (fun i : Fin n => C i))) = k

def distance_cond {F : Type*} [Field F] {n k d : ℕ}
    (C : Fin n → (Fin k → F)) : Prop :=
  ∀ S : Finset (Fin n),
    Module.rank F
        (Submodule.span F (C '' (S : Set (Fin n)))) < k →
      S.card ≤ n - d

def has_locality {F : Type*} [Field F] {n k r : ℕ}
    (C : Fin n → (Fin k → F)) : Prop :=
  ∀ i : Fin n, ∃ R : Finset (Fin n),
    i ∉ R ∧ R.card ≤ r ∧
      C i ∈ Submodule.span F (C '' (R : Set (Fin n)))

def claim_1 : Prop :=
  ∀ (F : Type*) [Field F] [Fintype F],
    PrimePower (Fintype.card F) →
    ∀ n k r d : ℕ,
      2 < d → d < r + 3 → r ∣ k →
      n = k + k / r + d - 2 →
      ¬∃ (C : Fin n → (Fin k → F)),
        full_rank C ∧ distance_cond (d := d) C ∧ has_locality (r := r) C

end Audit.A3806s9
