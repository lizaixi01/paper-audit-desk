import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3836s9

universe u

def CodeDistance {Fq : Type u} [Field Fq] {n k : Nat}
    (c : Fin n → Fin k → Fq) (d : Nat) : Prop :=
  ∀ S : Finset (Fin n),
    Module.finrank Fq (Submodule.span Fq (c '' S)) < k →
      S.card ≤ n - d

def CodeLocality {Fq : Type u} [Field Fq] {n k r : Nat}
    (c : Fin n → Fin k → Fq) : Prop :=
  ∀ i : Fin n, ∃ S : Finset (Fin n),
    i ∈ S ∧ (S.erase i).card ≤ r ∧
      ∃ a : Fin n → Fq,
        (∀ j ∈ S, a j ≠ 0) ∧ ∑ j ∈ S, a j • c j = 0

def claim_1 {Fq : Type u} [Field Fq] : Prop :=
  ∀ (n k r d : Nat),
    2 < d → d < r + 3 → r ∣ k →
    n = k + k / r + d - 2 →
    ¬ ∃ c : Fin n → Fin k → Fq,
      Module.finrank Fq (Submodule.span Fq (Set.range c)) = k ∧
      CodeDistance c d ∧ CodeLocality (r := r) c

end Audit.A3836s9
