import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3104s15

def hammingWeight {E : Type} [Field E] [DecidableEq E] {n : Nat} (v : Fin n → E) : Nat :=
  (Finset.univ.filter (fun i => v i ≠ 0)).card

def minDistEq {E : Type} [Field E] [DecidableEq E] {n : Nat} (C : Submodule E (Fin n → E)) (d : Nat) : Prop :=
  (∀ v ∈ C, v ≠ 0 → d ≤ hammingWeight v) ∧ ∃ v ∈ C, v ≠ 0 ∧ hammingWeight v = d

def hermitianInner {E : Type} [Field E] (σ : E ≃+* E) {n : Nat} (v w : Fin n → E) : E :=
  ∑ i, v i * σ (w i)

def hermitianDualSubmodule {E : Type} [Field E] (σ : E ≃+* E) {n : Nat} (C : Submodule E (Fin n → E)) : Submodule E (Fin n → E) where
  carrier := {v | ∀ w ∈ C, hermitianInner σ v w = 0}
  zero_mem' := by
    intro w hw
    show hermitianInner σ (0 : Fin n → E) w = 0
    unfold hermitianInner
    apply Finset.sum_eq_zero
    intro i _
    simp
  add_mem' := by
    intro a b ha hb w hw
    have ha' : hermitianInner σ a w = 0 := ha w hw
    have hb' : hermitianInner σ b w = 0 := hb w hw
    show hermitianInner σ (a + b) w = 0
    unfold hermitianInner at ha' hb' ⊢
    have hsum : (∑ i, (a + b) i * σ (w i)) = (∑ i, a i * σ (w i)) + (∑ i, b i * σ (w i)) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      show (a i + b i) * σ (w i) = a i * σ (w i) + b i * σ (w i)
      ring
    rw [hsum, ha', hb', add_zero]
  smul_mem' := by
    intro a v hv w hw
    have hv' : hermitianInner σ v w = 0 := hv w hw
    show hermitianInner σ (a • v) w = 0
    unfold hermitianInner at hv' ⊢
    have hsum : (∑ i, (a • v) i * σ (w i)) = a * (∑ i, v i * σ (w i)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      show (a • v) i * σ (w i) = a * (v i * σ (w i))
      simp [Pi.smul_apply, smul_eq_mul]
      ring
    rw [hsum, hv', mul_zero]

def hermitianDualContaining {E : Type} [Field E] (σ : E ≃+* E) {n : Nat} (C : Submodule E (Fin n → E)) : Prop :=
  hermitianDualSubmodule σ C ≤ C

def hermitianTranspose {E : Type} [Field E] (σ : E ≃+* E) {m n : Nat} (H : Matrix (Fin m) (Fin n) E) : Matrix (Fin n) (Fin m) E :=
  Matrix.of (fun i j => σ (H j i))

def hermitianDualContainingCodeExists {E : Type} [Field E] [DecidableEq E] (σ : E ≃+* E) (n k d : Nat) : Prop :=
  ∃ C : Submodule E (Fin n → E), Module.finrank E C = k ∧ minDistEq C d ∧ hermitianDualContaining σ C

def cssCodeExists {F E : Type} [Field F] [Field E] [DecidableEq E] (ι : F →+* E) (σ : E ≃+* E) (n : Nat) (kk : Int) (d : Nat) : Prop :=
  ∃ C : Submodule E (Fin n → E), ∃ kcl : Nat, ∃ m : Nat,
    Module.finrank E C = kcl ∧ minDistEq C d ∧ hermitianDualContaining σ C ∧
    kk = 2 * (kcl : Int) - (n : Int) ∧ kk = (m : Int) ∧
    Module.finrank E (hermitianDualSubmodule σ C) = n - kcl ∧
    ∃ enc : (Fin m → F) →ₗ[F] (Fin n → F), Function.Injective enc ∧ ∀ x, (fun i => ι (enc x i)) ∈ C

def eaqeccExists {F E : Type} [Field F] [Field E] [DecidableEq E] (ι : F →+* E) (σ : E ≃+* E) (n : Nat) (kk : Int) (d : Nat) (c : Nat) : Prop :=
  ∃ C : Submodule E (Fin n → E), ∃ kcl : Nat, ∃ m : Nat, ∃ rows : Nat, ∃ H : Matrix (Fin rows) (Fin n) E,
    Module.finrank E C = kcl ∧ minDistEq C d ∧
    (∀ v : Fin n → E, Matrix.mulVec H v = 0 ↔ v ∈ C) ∧
    c = Matrix.rank (H * hermitianTranspose σ H) ∧
    kk = 2 * (kcl : Int) - (n : Int) + (c : Int) ∧ kk = (m : Int) ∧
    ∃ enc : (Fin m → F) →ₗ[F] (Fin n → F), Function.Injective enc ∧ ∀ x, (fun i => ι (enc x i)) ∈ C

def claim_1 : Prop :=
  ∀ (F E : Type) [Field F] [Fintype F] [DecidableEq F] [Field E] [Fintype E] [DecidableEq E] (ι : F →+* E) (σ : E ≃+* E),
    IsPrimePow (Fintype.card F) → Function.Injective ι → (∀ a : F, σ (ι a) = ι a) → Function.Involutive σ → (∃ a : E, σ a ≠ a) → Fintype.card E = Fintype.card F ^ 2 →
    (∀ n k d : Nat, 0 < k → k ≤ n → 0 < d →
      (cssCodeExists ι σ n (2 * (k : Int) - (n : Int)) d ↔ hermitianDualContainingCodeExists σ n k d)) ∧
    (2 < Fintype.card F →
      ∀ n : Nat, ∀ kcss : Int, ∀ d : Nat, cssCodeExists ι σ n kcss d →
        ∀ kcl : Nat, kcss = 2 * (kcl : Int) - (n : Int) →
        (∀ c : Nat, 0 ≤ c → c ≤ n - kcl → ∃ d' : Nat, d ≤ d' ∧ eaqeccExists ι σ (n + c) (2 * (kcl : Int) - (n : Int)) d' c) ∧
        (∀ c : Nat, 1 ≤ c → (c : Int) ≤ (n : Int) - (kcl : Int) + 1 → ∃ d' : Nat, d ≤ d' ∧ eaqeccExists ι σ (n + 1) (2 * (kcl : Int) - (n : Int) - 1 + (c : Int)) d' c))

end Audit.A3104s15
