import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3454s12

open scoped BigOperators Classical

def hammingWeight {F : Type} [Zero F] [DecidableEq F] {n : ℕ} (x : Fin n → F) : ℕ :=
  (Finset.univ.filter (fun i => x i ≠ 0)).card

noncomputable def minimumDistance {F : Type} [Field F] [DecidableEq F] {n : ℕ}
    (C : Submodule F (Fin n → F)) : ℕ :=
  if ∃ c ∈ C, c ≠ 0 then sInf {w : ℕ | ∃ c ∈ C, c ≠ 0 ∧ hammingWeight c = w}
  else n+1

def complementaryDual {F : Type} [Field F] {n : ℕ}
    (C : Submodule F (Fin n → F)) : Prop :=
  ∀ x ∈ C, (∀ y ∈ C, ∑ i : Fin n, x i * y i = 0) → x = 0

set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  ∀ (p m : ℕ), Nat.Prime p → 0 < m →
    ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F], Fintype.card F = p^m →
    ∀ k : ℕ, 0 < k → k ∣ p^m-1 → k < p^m-1 →
      ∃ C : Submodule F (Fin (2*k+1) → F),
        Module.finrank F C = k ∧
        minimumDistance C = (2*k+1)+1-Module.finrank F C ∧ complementaryDual C

end Audit.A3454s12
