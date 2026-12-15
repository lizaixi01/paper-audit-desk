import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3748s41

def SuppSet {F : Type*} [Ring F] {n : ℕ} (v : Fin n → F) : Set (Fin n) :=
  {i : Fin n | v i ≠ 0}

def dotL {F : Type*} [CommRing F] {n : ℕ} (v : Fin n → F) :
    (Fin n → F) →ₗ[F] F :=
  ∑ i : Fin n, (v i) • (LinearMap.proj i : (Fin n → F) →ₗ[F] F)

def orthSpace {F : Type*} [Field F] {n : ℕ} (L : Submodule F (Fin n → F)) :
    Submodule F (Fin n → F) :=
  ⨅ v : L, LinearMap.ker (dotL (v : Fin n → F))

def isKCore {F : Type*} [Field F] {n : ℕ} (L : Submodule F (Fin n → F))
    (S : Set (Fin n)) : Prop :=
  ∀ v ∈ L, ¬ SuppSet v ⊆ S

def isInfoSet {F : Type*} [Field F] {n : ℕ} (W : Submodule F (Fin n → F))
    (I : Set (Fin n)) : Prop :=
  (∀ x ∈ W, ∀ y ∈ W, (∀ i ∈ I, x i = y i) → x = y) ∧
    I.ncard = Module.finrank F W

def isGeneratorOf {F : Type*} [Field F] {m n : ℕ}
    (B : Matrix (Fin m) (Fin n) F) (W : Submodule F (Fin n → F)) : Prop :=
  (∀ r : Fin m, B r ∈ W) ∧
    ∀ w ∈ W, ∃ c : Fin m → F, w = ∑ r : Fin m, c r • B r

def columnsLinIndep {F : Type*} [Field F] {m n : ℕ} (B : Matrix (Fin m) (Fin n) F)
    (S : Set (Fin n)) : Prop :=
  LinearIndependent F (fun i : S => (fun r : Fin m => B r (i : Fin n)))

def claim_1 : Prop :=
  ∀ {F : Type*} [Field F] {n : ℕ} (L : Submodule F (Fin n → F))
    (k : ℕ) (S : Set (Fin n)), S.ncard = k →
    (isKCore L S ↔ ∃ I : Set (Fin n), isInfoSet (orthSpace L) I ∧ S ⊆ I) ∧
      (isKCore L S ↔
        ∀ B : Matrix (Fin (n - Module.finrank F L)) (Fin n) F,
          isGeneratorOf B (orthSpace L) → columnsLinIndep B S)

end Audit.A3748s41
