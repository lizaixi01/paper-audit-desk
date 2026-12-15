import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3806s39

def IsPrimePower (q : ℕ) : Prop :=
  ∃ p e : ℕ, Nat.Prime p ∧ 1 ≤ e ∧ q = p ^ e

noncomputable def Loc {F : Type} [Field F] {k : ℕ} (C : Finset (Fin k → F)) (c : Fin k → F) : ℕ :=
  sInf {r : ℕ | ∃ R : Finset (Fin k → F), R ⊆ C ∧ R.card = r ∧
    ∃ lam : (Fin k → F) → F, c = ∑ j ∈ R, lam j • j}

def claim_1 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] (q n k d r : ℕ),
    IsPrimePower q →
    Fintype.card F = q →
    d < r + 3 →
    r < k →
    r ∣ k →
    n = k + k / r + d - 2 →
    ∀ (C Cdoubleprime : Finset (Fin k → F)) (cdoubleprime : Fin k → F)
      (L : Finset (Fin k → F)) (ell : ℕ),
      Cdoubleprime ⊆ C →
      cdoubleprime ∈ Cdoubleprime →
      L ⊆ C →
      ell = Loc C cdoubleprime →
      L.card = ell →
      cdoubleprime = ∑ i ∈ L, i

end Audit.A3806s39
