import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2920s1

noncomputable def repCount {l : ℕ} (a : Fin l → ℕ) (n : ℤ) : ℕ :=
  if n < 0 then 0
  else
    ((Finset.univ : Finset (Fin l → Fin (n.toNat + 1))).filter
      (fun x => (∑ i : Fin l, a i * (x i : ℕ)) = n.toNat)).card

noncomputable def pFrobenius {l : ℕ} (a : Fin l → ℕ) (p : ℤ) : ℤ :=
  sSup { n : ℤ | (repCount a n : ℤ) ≤ p }

noncomputable def pSylvester {l : ℕ} (a : Fin l → ℕ) (p : ℤ) : ℕ :=
  Set.ncard { n : ℕ | (repCount a (n : ℤ) : ℤ) ≤ p }

noncomputable def pApery {l : ℕ} (a : Fin l → ℕ) (hl : 0 < l) (p : ℤ) (j : ℕ) : ℕ :=
  sInf { m : ℕ | m % a ⟨0, hl⟩ = j ∧ (repCount a (m : ℤ) : ℤ) ≥ p + 1 }

def claim_1 : Prop :=
  ∀ (k p μ : ℤ) (_ : k ≥ 2) (_ : p ≥ 0) (_ : μ ≥ 1)
    (l : ℕ) (hl : 0 < l) (a : Fin l → ℕ)
    (ha : ∀ i : Fin l, 0 < a i)
    (_ : Finset.univ.gcd a = 1),
    haveI : NeZero (a ⟨0, hl⟩) := ⟨Nat.ne_of_gt (ha ⟨0, hl⟩)⟩
    pFrobenius a p =
      (Finset.univ.sup' Finset.univ_nonempty
        (fun j : Fin (a ⟨0, hl⟩) => (pApery a hl p (j : ℕ) : ℤ))) - (a ⟨0, hl⟩ : ℤ) ∧
    (pSylvester a p : ℚ) =
      (1 / (a ⟨0, hl⟩ : ℚ)) *
        (∑ j : Fin (a ⟨0, hl⟩), (pApery a hl p (j : ℕ) : ℚ)) -
      ((a ⟨0, hl⟩ : ℚ) - 1) / 2

end Audit.A2920s1
