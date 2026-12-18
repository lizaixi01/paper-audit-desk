import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3104s15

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
  ∀ i j a b, (∑ x, star (U x i a) * U x j b) = if a=b ∧ i=j then 1 else 0


noncomputable def extendOperator {q n : ℕ} (S : Finset (Fin n))
    (B : (S → Fin q) → (S → Fin q) → ℂ) (x y : Basis q n) : ℂ :=
  if ∀ r, r ∉ S → x r = y r then B (fun r => x r.val) (fun r => y r.val) else 0

def corrects {q n k c : ℕ} (U : Encoding q n k c) (d : ℕ) : Prop :=
  ∀ S : Finset (Fin n), S.card < d →
    ∀ B : (S → Fin q) → (S → Fin q) → ℂ, ∃ z : ℂ,
    (k=0 → z*(q:ℂ)^n = ∑ x, extendOperator S B x x) ∧
    ∀ i j, (∑ b, ∑ x, ∑ y, star (U x i b) * extendOperator S B x y * U y j b) =
      if i=j then (q:ℂ)^c*z else 0

def quantum (q n : ℕ) (K : ℤ) (d : ℕ) (c : ℤ) : Prop :=
  ∃ k t : ℕ, (k:ℤ)=K ∧ (t:ℤ)=c ∧ ∃ U : Encoding q n k t,
    IsPrimePow q ∧ 0 < n ∧ 0 < d ∧ d ≤ n+1 ∧ isometry U ∧ corrects U d

def mdsQuantum (q n : ℕ) (K : ℤ) (d : ℕ) (c : ℤ) : Prop :=
  quantum q n K d c ∧ (n:ℤ)+c-K = 2*((d:ℤ)-1)



noncomputable def rowSpace {F : Type} [Field F] {n k : ℕ} (A : Matrix (Fin k) (Fin n) F) :
    Submodule F (Fin n → F) :=
  (Matrix.transpose A).mulVecLin.range

def css (F : Type) [Field F] [Fintype F] (q n : ℕ) (K : ℤ) (d : ℕ) : Prop :=
  ∃ m : ℕ, ∃ C : Submodule F (Fin n → F), ∃ H : Matrix (Fin (n-m)) (Fin n) F,
    classicalParameters C m d ∧ rowSpace H = orthogonal q C ∧
    H.rank = n-m ∧ rowSpace H ≤ C ∧ K = 2*(m:ℤ)-n ∧ quantum q n K d 0

set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  ∀ (q : ℕ), IsPrimePow q →
    ∀ (F : Type) [Field F] [Fintype F], Fintype.card F = q^2 →
      (∀ n k d : ℕ, 0 < k → k ≤ n → 0 < d →
        ((∃ C : Submodule F (Fin n → F), classicalParameters C k d ∧ orthogonal q C ≤ C) ↔
          css F q n (2*(k:ℤ)-n) d)) ∧
      (∀ n k d : ℕ, 0 < n → k ≤ n → 0 < d → css F q n k d →
        (∀ c ≤ n-k, ∃ d' ≥ d, quantum q (n+c) (2*(k:ℤ)-n) d' c) ∧
        (∀ c : ℕ, 1 ≤ c → c ≤ n-k+1 → ∃ d' ≥ d,
          quantum q (n+1) (2*(k:ℤ)-n-1+c) d' c))

end Audit.A3104s15
