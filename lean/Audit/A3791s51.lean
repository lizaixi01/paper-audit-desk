import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3791s51

universe u

variable {F : Type u} [Field F]

noncomputable def loc (n k : ℕ) (c : Fin n → Fin k → F) (i : Fin n) : ℕ :=
  sInf {r : ℕ | ∃ (R : Finset (Fin n)), R.card = r ∧ i ∉ R ∧
    ∃ (coeff : Fin n → F), c i = fun m => ∑ j ∈ R, coeff j * c j m}

def infoLocality (n k r : ℕ) (c : Fin n → Fin k → F) : Prop :=
  ∃ (I : Finset (Fin n)),
    (∀ i ∈ I, loc n k c i ≤ r) ∧
    Submodule.span F {v : Fin k → F | ∃ i ∈ I, c i = v} = ⊤

def hasDistance (n k d : ℕ) (c : Fin n → Fin k → F) : Prop :=
  ∀ (S : Finset (Fin n)),
    Submodule.span F {v : Fin k → F | ∃ i ∈ S, c i = v} ≠ ⊤ →
    S.card ≤ n - d

def isSystematic (n k : ℕ) (hkn : k ≤ n) (c : Fin n → Fin k → F) : Prop :=
  ∀ i : Fin k, c ⟨i.val, lt_of_lt_of_le i.isLt hkn⟩ = fun m => if i = m then 1 else 0

def isOptimalRDCode (n k d r : ℕ) (c : Fin n → Fin k → F) : Prop :=
  r < k ∧
  n - k = k / r + d - 2 ∧
  infoLocality n k r c ∧
  hasDistance n k d c

def claim_1 : Prop :=
  ∀ {n k d r : ℕ} (hkn : k ≤ n) (c : Fin n → Fin k → F),
    r < d + 3 →
    r ∣ k →
    isOptimalRDCode n k d r c →
    isSystematic n k hkn c →
    ∃ (I C' C'' : Finset (Fin n)),
      I ∪ C' ∪ C'' = Finset.univ ∧
      I ∩ C' = ∅ ∧ I ∩ C'' = ∅ ∧ C' ∩ C'' = ∅ ∧
      (∀ i ∈ I ∪ C', loc n k c i = r) ∧
      (∀ i ∈ C'', loc n k c i > r)

end Audit.A3791s51
