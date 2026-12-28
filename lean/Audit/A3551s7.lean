import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3551s7

abbrev EdgeSet (n r : ℕ) : Type := {e : Finset (Fin n) // e.card = r}

abbrev CliqueSet (n q : ℕ) : Type := {Q : Finset (Fin n) // Q.card = q}

def Kdiv (q r n : ℕ) (J : EdgeSet n r → ℤ) : Prop :=
  ∀ i : ℕ, i ≤ r → ∀ f : Finset (Fin n), f.card = i →
    (Nat.choose (q - i) (r - i) : ℤ) ∣
      ∑ e : EdgeSet n r, if f ⊆ e.val then J e else 0

def boundary (q r n : ℕ) (Phi : CliqueSet n q → ℤ) (e : EdgeSet n r) : ℤ :=
  ∑ Q : CliqueSet n q, if e.val ⊆ Q.val then Phi Q else 0

def claim_1 : Prop :=
  ∀ q r n : ℕ, 1 ≤ r → r < q → q + r ≤ n →
    ∀ J : EdgeSet n r → ℤ,
      Kdiv q r n J →
        ∃ Phi : CliqueSet n q → ℤ,
          ∀ e : EdgeSet n r, boundary q r n Phi e = J e

end Audit.A3551s7
