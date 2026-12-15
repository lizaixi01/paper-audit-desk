import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3713s51

def Rep (F : Type*) [Field F] {k : ℕ} (C : Finset (Fin k → F)) (c : Fin k → F) (r : ℕ) : Prop :=
  ∃ R : Finset (Fin k → F), R ⊆ C ∧ R.card = r ∧ ∃ coeff : (Fin k → F) → F, c = ∑ j ∈ R, coeff j • j

def LocEq (F : Type*) [Field F] {k : ℕ} (C : Finset (Fin k → F)) (c : Fin k → F) (r : ℕ) : Prop :=
  Rep F C c r ∧ ∀ s : ℕ, s < r → ¬ Rep F C c s

def LocGt (F : Type*) [Field F] {k : ℕ} (C : Finset (Fin k → F)) (c : Fin k → F) (r : ℕ) : Prop :=
  ∀ s : ℕ, s ≤ r → ¬ Rep F C c s

def HasInformationLocality (F : Type*) [Field F] {k : ℕ} (C : Finset (Fin k → F)) (r : ℕ) : Prop :=
  ∃ I : Finset (Fin k → F), I ⊆ C ∧ Submodule.span F (↑I : Set (Fin k → F)) = ⊤ ∧ ∀ c ∈ I, Rep F C c r

def HasDistance (F : Type*) [Field F] {k n d : ℕ} (C : Finset (Fin k → F)) : Prop :=
  ∀ S : Finset (Fin k → F), S ⊆ C → Module.finrank F (Submodule.span F (↑S : Set (Fin k → F))) ≤ k - 1 → S.card ≤ n - d

def IsSystematic (F : Type*) [Field F] {k : ℕ} (C : Finset (Fin k → F)) : Prop :=
  ∀ i : Fin k, Function.update (0 : Fin k → F) i 1 ∈ C

def claim_1 : Prop :=
  ∀ (F : Type*) [Field F] [Fintype F] (n k d r : ℕ) (C : Finset (Fin k → F)),
    C.card = n →
    Module.finrank F (Submodule.span F (↑C : Set (Fin k → F))) = k →
    HasDistance F (n := n) (d := d) C →
    IsSystematic F C →
    HasInformationLocality F C r →
    r < d + 3 →
    r ∣ k →
    r < k →
    n = k + k / r + d - 2 →
    ∃ I Cp Cpp : Finset (Fin k → F),
      (∀ c : Fin k → F, c ∈ C ↔ c ∈ I ∨ c ∈ Cp ∨ c ∈ Cpp) ∧
      (∀ c ∈ I, c ∉ Cp ∧ c ∉ Cpp) ∧
      (∀ c ∈ Cp, c ∉ Cpp) ∧
      (∀ c ∈ I, LocEq F C c r) ∧
      (∀ c ∈ Cp, LocEq F C c r) ∧
      ∀ c ∈ Cpp, LocGt F C c r

end Audit.A3713s51
