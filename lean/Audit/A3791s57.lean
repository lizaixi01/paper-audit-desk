import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3791s57

def LocLe {F : Type} [Field F] {k n : ℕ} (C : Fin n → Fin k → F) (i : Fin n) (r : ℕ) : Prop :=
  ∃ R : Finset (Fin n), R.card ≤ r ∧ ∃ coeff : Fin n → F, C i = ∑ j ∈ R, coeff j • C j

def HasInfoLoc {F : Type} [Field F] {k n : ℕ} (C : Fin n → Fin k → F) (r : ℕ) : Prop :=
  ∃ e : Fin k → Fin n, LinearIndependent F (fun t => C (e t)) ∧ ∀ t, LocLe C (e t) r

def AtLeastDist {F : Type} [Field F] {k n : ℕ} (C : Fin n → Fin k → F) (d : ℕ) : Prop :=
  ∀ x : Fin k → F, x ≠ 0 →
    d ≤ (Function.support (fun i => ∑ t, C i t * x t)).ncard

def suppOf {F : Type} [Field F] {k n : ℕ} (C : Fin n → Fin k → F) (i : Fin n) : Set (Fin k) :=
  {t | C i t ≠ 0}

def IsCode {F : Type} [Field F] {k n : ℕ} (C : Fin n → Fin k → F) (r d : ℕ) : Prop :=
  HasInfoLoc C r ∧ AtLeastDist C d

def OptimalEq (k r d n : ℕ) : Prop :=
  (n : ℤ) = (k : ℤ) + ((k / r : ℕ) : ℤ) + (d : ℤ) - 2

def FixesSupport {F : Type} [Field F] (k r d n : ℕ) : Prop :=
  ∃ supp : Fin n → Set (Fin k), ∀ C : Fin n → Fin k → F, IsCode C r d → OptimalEq k r d n →
    ∀ j : Fin n, k ≤ j.val → suppOf C j = supp j

def claim_1 : Prop :=
  ∀ (k r d n : ℕ) (F : Type) [Field F], 0 < r → r ∣ k → r < k → 2 ≤ d →
    OptimalEq k r d n → (d < r + 3 → True) → FixesSupport (F := F) k r d n → r < d + 3

end Audit.A3791s57
