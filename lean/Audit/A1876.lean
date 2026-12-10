import Mathlib.Logic.Equiv.Fin.Basic

set_option autoImplicit false

namespace Audit.A1876

def claim_1 : Prop :=
  ∀ (m n : Nat), ∃ e : (Fin m × Fin n) ≃ Fin (m*n),
    ∀ a b, (e (a,b)).val = n*a.val+b.val

def claim_2 : Prop :=
  ∀ m : Nat, 0 < m → ∃ a : Fin (m*2), a.val/2 = m

end Audit.A1876
