import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2992s19

open scoped BigOperators
open Classical

def pairHermitian {F : Type} [Field F] {n : ℕ} (q : ℕ) (u v : Fin n → F) : F :=
  ∑ i, (v i)^q * u i

def orthogonal {F : Type} [Field F] {n : ℕ} (q : ℕ)
    (C : Submodule F (Fin n → F)) : Submodule F (Fin n → F) where
  carrier := {u | ∀ v ∈ C, pairHermitian q u v = 0}
  zero_mem' := by
    intro v hv
    change (∑ i : Fin n, (v i)^q * 0) = 0
    calc
      _ = ∑ _ : Fin n, (0 : F) := Finset.sum_congr rfl (fun i _ => mul_zero _)
      _ = 0 := Finset.sum_const_zero
  add_mem' := by
    intro u w hu hw v hv
    change (∑ i, (v i)^q * (u i + w i)) = 0
    calc
      _ = (∑ i, (v i)^q * u i) + ∑ i, (v i)^q * w i := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl (fun i _ => mul_add _ _ _)
      _ = 0 := by
        change pairHermitian q u v + pairHermitian q w v = 0
        rw [hu v hv,hw v hv,add_zero]
  smul_mem' := by
    intro a u hu v hv
    change (∑ i, (v i)^q * (a*u i)) = 0
    calc
      _ = a * ∑ i, (v i)^q * u i := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun i _ => mul_left_comm _ _ _)
      _ = 0 := by
        change a * pairHermitian q u v = 0
        rw [hu v hv,mul_zero]

noncomputable def hullSize {F : Type} [Field F] {n : ℕ} (q : ℕ)
    (C : Submodule F (Fin n → F)) : ℕ :=
  Module.finrank F ↥(C ⊓ orthogonal q C)

noncomputable def weight {F : Type} [Field F] {n : ℕ} (u : Fin n → F) : ℕ :=
  (Finset.univ.filter (fun i => u i ≠ 0)).card

def classicalParameters {F : Type} [Field F] {n : ℕ}
    (C : Submodule F (Fin n → F)) (k d : ℕ) : Prop :=
  0 < k ∧ k ≤ n ∧ 0 < d ∧ Module.finrank F C = k ∧
    (∀ v ∈ C, v ≠ 0 → d ≤ weight v) ∧
    ∃ v ∈ C, v ≠ 0 ∧ weight v = d

def admissibleLength (q n : ℕ) : Prop :=
  ∃ r : ℕ, 1 ≤ r ∧ r ≤ q+1 ∧ (n=(q-1)*r ∨ n=(q-1)*r+1) ∧ Nat.Coprime n q

abbrev Basis (q n : ℕ) := Fin n → Fin q
abbrev Encoding (q n k c : ℕ) := Basis q n → Basis q k → Basis q c → ℂ

def isometry {q n k c : ℕ} (U : Encoding q n k c) : Prop :=
  ∀ i j a b, (∑ x, star (U x i a) * U x j b) = if i=j ∧ a=b then 1 else 0


noncomputable def compressed {q n k c : ℕ} (U : Encoding q n k c)
    (S : Finset (Fin n)) (a b : Basis q n) (i j : Basis q k) : ℂ :=
  ∑ z, ∑ x, ∑ y,
    if (∀ r ∈ S, x r = a r ∧ y r = b r) ∧ (∀ r ∉ S, x r = y r)
    then star (U x i z) * U y j z else 0

def corrects {q n k c : ℕ} (U : Encoding q n k c) (d : ℕ) : Prop :=
  ∀ S : Finset (Fin n), S.card < d → ∀ a b : Basis q n, ∃ t : ℂ,
    (k = 0 → t*(q:ℂ)^S.card = if ∀ r ∈ S, a r = b r then (q:ℂ)^c else 0) ∧
    ∀ i j, compressed U S a b i j = if i=j then t else 0

def quantum (q n : ℕ) (K d c : ℤ) : Prop :=
  0 ≤ K ∧ 0 < d ∧ 0 ≤ c ∧
  0 < d.toNat ∧ ∃ U : Encoding q n K.toNat c.toNat,
    isometry U ∧ corrects U d.toNat

def mdsQuantum (q n : ℕ) (K d c : ℤ) : Prop :=
  quantum q n K d c ∧ (n:ℤ)+c-K = 2*(d-1)

set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  ∀ (q n k : ℕ), IsPrimePow q → 2 < q → admissibleLength q n → q-1 ≤ k → k < 2*(q-1) →
    (∃ (F : Type) (_field : Field F) (_finite : Fintype F), Fintype.card F=q^2 ∧
      ∃ C : Submodule F (Fin n → F), classicalParameters C k (n-k+1) ∧
        classicalParameters (orthogonal q C) (n-k) (k+1) ∧ (hullSize q C : ℤ)=(k:ℤ)-2) ∧
    mdsQuantum q n 2 ((n:ℤ)-k+1) ((n:ℤ)-2*k+2) ∧
    mdsQuantum q n ((n:ℤ)-2*k+2) (k+1) 2

end Audit.A2992s19
