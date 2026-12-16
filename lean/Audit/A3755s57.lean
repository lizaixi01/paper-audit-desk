import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3755s57

def locLE (F : Type) [Field F] {n k : ℕ} (pts : Fin n → Fin k → F) (i : Fin n) (r : ℕ) : Prop :=
  ∃ s : ℕ, s ≤ r ∧ ∃ R : Finset (Fin n), R.card = s ∧ ∃ lam : Fin n → F,
    pts i = ∑ j ∈ R, lam j • pts j

def infoLoc (F : Type) [Field F] {n k : ℕ} (pts : Fin n → Fin k → F) (r : ℕ) : Prop :=
  ∃ I : Finset (Fin n), Submodule.span F (pts '' ↑I) = ⊤ ∧ ∀ i ∈ I, locLE F pts i r

def codePred (F : Type) [Field F] (n k d : ℕ) (pts : Fin n → Fin k → F) : Prop :=
  Function.Injective pts ∧ Submodule.span F (Set.range pts) = ⊤ ∧
    ∀ S : Finset (Fin n),
      Module.finrank F (Submodule.span F (pts '' ↑S)) ≤ k - 1 → S.card ≤ n - d

def edgeSet (F : Type) [Field F] {n k : ℕ} (pts : Fin n → Fin k → F)
    (S : Finset (Fin n)) : Prop :=
  ∃ lam : Fin n → F, (∀ i ∈ S, lam i ≠ 0) ∧ ∑ i ∈ S, lam i • pts i = 0

def strongStructure (F : Type) [Field F] {n k : ℕ} (pts : Fin n → Fin k → F)
    (r : ℕ) : Prop :=
  ∀ S : Finset (Fin n), edgeSet F pts S →
    S.card = r + 1 ∧ ∀ T : Finset (Fin n), edgeSet F pts T → S ≠ T →
      ∀ a ∈ S, a ∉ T

def claim_1 : Prop :=
  ∀ (F : Type) [Field F] (n k d r : ℕ) (pts : Fin n → Fin k → F),
    0 < k → 0 < r → 2 ≤ d → d ≤ n → r ∣ k → r < k →
    n + 2 = k + k / r + d →
    codePred F n k d pts →
    infoLoc F pts r →
    (strongStructure F pts r ∧
      (d < r + 3 → strongStructure F pts r) ∧
      (strongStructure F pts r → r < d + 3))

end Audit.A3755s57
