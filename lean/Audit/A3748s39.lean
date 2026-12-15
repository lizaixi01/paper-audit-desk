import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3748s39

noncomputable def Loc {F : Type*} [Field F] {k : ℕ} (C : Finset (Fin k → F)) (c : Fin k → F) : ℕ :=
  sInf {r : ℕ | ∃ (R : Finset (Fin k → F)) (lam : (Fin k → F) → F),
    R.card = r ∧ c = ∑ j ∈ R, lam j • j}

def claim_1 : Prop :=
  ∀ {F : Type*} [Field F] {k : ℕ}
    (C : Finset (Fin k → F)) (C'' : Finset (Fin k → F)),
    C'' ⊆ C →
    ∀ c'' ∈ C'',
      let ℓ := Loc C c''
      ∃ L : Finset (Fin k → F),
        L.card = ℓ ∧ c'' = ∑ i ∈ L, i

end Audit.A3748s39
