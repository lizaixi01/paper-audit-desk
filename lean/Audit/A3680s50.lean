import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3680s50

def CodeLocality {F : Type} [Field F] {n k : Nat} (C : Fin n → (Fin k → F))
    (i : Fin n) (r : Nat) : Prop :=
  ∃ R : Finset (Fin n), i ∉ R ∧ R.card ≤ r ∧
    C i ∈ Submodule.span F (C '' (R : Set (Fin n)))

def CodeInformationLocality {F : Type} [Field F] {n k : Nat}
    (C : Fin n → (Fin k → F)) (r : Nat) : Prop :=
  ∃ I : Finset (Fin n),
    Module.finrank F (Submodule.span F (C '' (I : Set (Fin n)))) = k ∧
    ∀ i ∈ I, CodeLocality C i r

def CodeDistance {F : Type} [Field F] {n k : Nat}
    (C : Fin n → (Fin k → F)) (d : Nat) : Prop :=
  Module.finrank F (Submodule.span F (Set.range C)) = k ∧
  ∀ f : (Fin k → F) →ₗ[F] F, f ≠ 0 →
    d ≤ n - Nat.card {i : Fin n // f (C i) = 0}

def claim_1 : Prop :=
  ∀ (F : Type) [Field F] (n k r d : Nat),
    0 < r → 0 < k → 0 < d →
    ∀ C : Fin n → (Fin k → F),
      CodeInformationLocality C r →
      CodeDistance C d →
      n = k + (k + r - 1) / r + d - 2 →
      ¬ r ∣ k →
      ∃ C' : Fin (n + 1) → (Fin (k + 1) → F),
        CodeInformationLocality C' r ∧
        CodeDistance C' d ∧
        n + 1 = (k + 1) + (k + r - 1) / r + d - 2

end Audit.A3680s50
