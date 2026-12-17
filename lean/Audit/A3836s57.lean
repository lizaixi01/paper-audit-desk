import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3836s57

open Finset
open scoped Classical

private noncomputable def support {F J : Type} [Field F] [Fintype J]
    (x : J → F) : Finset J :=
  univ.filter fun j => x j ≠ 0

private def systematicAt {F J : Type} [Field F] {k : ℕ}
    (C : J → Fin k → F) (basis : Fin k ↪ J) : Prop :=
  ∀ j, C (basis j) = Pi.single j 1

private def repairsBy {F J : Type} [Field F] [DecidableEq J] {k : ℕ}
    (C : J → Fin k → F) (j : J) (r : ℕ) : Prop :=
  ∃ R : Finset J, j ∉ R ∧ R.card ≤ r ∧ C j ∈ Submodule.span F (C '' (R : Set J))

def certified {F J : Type} [Field F] [Fintype J] [DecidableEq J] {k : ℕ}
    (C : J → Fin k → F) (basis : Fin k ↪ J) (n r d : ℕ) : Prop :=
  Fintype.card J = n ∧ Function.Injective C ∧
  0 < k ∧ 0 < d ∧ Module.finrank F (Submodule.span F (Set.range C)) = k ∧
  (∀ x : Fin k → F, x ≠ 0 → d ≤ (support fun j => C j ⬝ᵥ x).card) ∧
  (∃ x : Fin k → F, x ≠ 0 ∧ d = (support fun j => C j ⬝ᵥ x).card) ∧
  (∀ j, repairsBy C (basis j) r) ∧ systematicAt C basis

def paritySupports {F J : Type} [Field F] [Fintype J] [DecidableEq J] {k : ℕ}
    (C : J → Fin k → F) (basis : Fin k ↪ J) (r d : ℕ) : Prop :=
  ∃ L H : Finset J,
    L.card = k / r ∧ H.card = d - 2 ∧
    ((univ.image basis) ∪ L ∪ H = univ) ∧
    Disjoint (univ.image basis) L ∧ Disjoint (univ.image basis) H ∧ Disjoint L H ∧
    (∀ i ∈ L, (support (C i)).card = r) ∧
    (∀ i ∈ L, ∀ j ∈ L, i ≠ j → Disjoint (support (C i)) (support (C j))) ∧
    (∀ m, ∃ i ∈ L, C i m ≠ 0) ∧
    (∀ i ∈ H, (support (C i)).card = k) ∧ systematicAt C basis

set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  ∀ k r d n : ℕ, r ∣ k → 0 < r → r < k → 2 ≤ d → n + 2 = k + k / r + d →
    (∃ (F : Type) (_ : Field F) (_ : Fintype F) (J : Type) (_ : Fintype J) (_ : DecidableEq J)
      (C : J → Fin k → F) (basis : Fin k ↪ J), certified C basis n r d) →
    (∀ (F : Type) [Field F] [Fintype F] (J : Type) [Fintype J] [DecidableEq J]
      (C : J → Fin k → F) (basis : Fin k ↪ J),
      certified C basis n r d → paritySupports C basis r d) →
    r < d + 3

end Audit.A3836s57
