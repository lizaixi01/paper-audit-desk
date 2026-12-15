import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3680s39

noncomputable def Loc {F : Type*} [Field F] {k n : ℕ} (pts : Fin n → Fin k → F) (i : Fin n) : ℕ :=
  sInf {m : ℕ | ∃ R : Finset (Fin n), R.card = m ∧ ∃ lam : Fin n → F, pts i = ∑ j ∈ R, lam j • pts j}

def IsPrimePower (q : ℕ) : Prop :=
  ∃ p e : ℕ, Nat.Prime p ∧ 0 < e ∧ p ^ e = q

def claim_1 : Prop :=
  ∀ (F : Type*) [Field F] [Fintype F] (q k r d n : ℕ),
    Fintype.card F = q →
    IsPrimePower q →
    d < r + 3 →
    r < k →
    r ∣ k →
    n = k + k / r + d - 2 →
    ∀ pts : Fin n → Fin k → F,
      Function.Injective pts →
      (∀ i : Fin n, ∀ hi : i.val < k, pts i = fun t : Fin k => if t.val = i.val then (1 : F) else 0) →
      ∀ i : Fin n,
        k + k / r ≤ i.val →
        ∃ L : Finset (Fin n), L.card = Loc pts i ∧ pts i = ∑ j ∈ L, pts j

end Audit.A3680s39
