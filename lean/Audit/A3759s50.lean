import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3759s50

noncomputable def loc (F : Type) [Fintype F] [Field F] {k : ℕ} (C : Finset (Fin k → F))
    (c : Fin k → F) : ℕ :=
  sInf {r : ℕ | ∃ R : Finset (Fin k → F), R ⊆ C ∧ R.card = r ∧
    c ∈ Submodule.span F (R : Set (Fin k → F))}

def hasFullRank (F : Type) [Fintype F] [Field F] {k : ℕ}
    (S : Finset (Fin k → F)) : Prop :=
  Module.finrank F (Submodule.span F (S : Set (Fin k → F))) = k

def hasDistance (F : Type) [Fintype F] [Field F] {k : ℕ}
    (C : Finset (Fin k → F)) (n d : ℕ) : Prop :=
  ∀ S : Finset (Fin k → F), S ⊆ C →
    Module.finrank F (Submodule.span F (S : Set (Fin k → F))) ≤ k - 1 →
    S.card ≤ n - d

def hasInfoLocality (F : Type) [Fintype F] [Field F] {k : ℕ}
    (C : Finset (Fin k → F)) (r : ℕ) : Prop :=
  ∃ I : Finset (Fin k → F), I ⊆ C ∧ hasFullRank F I ∧
    ∀ c ∈ I, loc F C c ≤ r

def isCode (F : Type) [Fintype F] [Field F] (k n d r : ℕ)
    (C : Finset (Fin k → F)) : Prop :=
  C.card = n ∧ hasFullRank F C ∧ hasDistance F C n d ∧ hasInfoLocality F C r

def claim_1 : Prop :=
  ∀ (F : Type) [Fintype F] [Field F] (k r d n : ℕ), ¬ r ∣ k →
    ∀ C : Finset (Fin k → F),
      isCode F k n d r C →
      n - k = (k + r - 1) / r + d - 2 →
      ∃ C' : Finset (Fin (k + 1) → F), isCode F (k + 1) n d r C'

end Audit.A3759s50
