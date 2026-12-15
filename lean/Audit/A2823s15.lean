import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2823s15

noncomputable def traceProd {F : Type} [Field F] {k m : ℕ}
    (M N : Matrix (Fin k) (Fin m) F) : F :=
  ∑ i : Fin k, (M * N.transpose) i i

def delsarteDual {F : Type} [Field F] {k m : ℕ}
    (C : Set (Matrix (Fin k) (Fin m) F)) : Set (Matrix (Fin k) (Fin m) F) :=
  {N | ∀ M ∈ C, traceProd M N = 0}

def IsDelsarteCode {F : Type} [Field F] {k m : ℕ}
    (C : Set (Matrix (Fin k) (Fin m) F)) : Prop :=
  (0 : Matrix (Fin k) (Fin m) F) ∈ C ∧
  (∀ M ∈ C, ∀ N ∈ C, M + N ∈ C) ∧
  (∀ (c : F) (M : Matrix (Fin k) (Fin m) F), M ∈ C → c • M ∈ C)

noncomputable def minrk {F : Type} [Field F] {k m : ℕ}
    (C : Set (Matrix (Fin k) (Fin m) F)) : ℕ :=
  sInf {i : ℕ | ∃ M ∈ C, M ≠ 0 ∧ M.rank = i}

noncomputable def codeDim (F : Type) [Field F] (k m : ℕ)
    (C : Set (Matrix (Fin k) (Fin m) F)) : ℕ :=
  Module.finrank F (Submodule.span F C)

noncomputable def IsMRD {F : Type} [Field F] {k m : ℕ}
    (C : Set (Matrix (Fin k) (Fin m) F)) : Prop :=
  C = {0} ∨ codeDim F k m C = max k m * (min k m - minrk C + 1)

def claim_1 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F], ∀ (k m : ℕ), 0 < k → 0 < m →
    ∀ C : Set (Matrix (Fin k) (Fin m) F), IsDelsarteCode C → IsMRD C →
      IsMRD (delsarteDual C)

end Audit.A2823s15
