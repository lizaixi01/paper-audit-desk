import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2889s13

open scoped BigOperators
open Classical

def pairHermitian {F : Type} [Field F] {n : ℕ} (q : ℕ) (u v : Fin n → F) : F :=
  ∑ i, u i * (v i)^q

def orthogonal {F : Type} [Field F] {n : ℕ} (q : ℕ)
    (C : Submodule F (Fin n → F)) : Submodule F (Fin n → F) where
  carrier := {u | ∀ v ∈ C, pairHermitian q u v = 0}
  zero_mem' := by
    intro v hv
    change (∑ i : Fin n, 0 * (v i)^q) = 0
    calc
      _ = ∑ _ : Fin n, (0 : F) := Finset.sum_congr rfl (fun i _ => zero_mul _)
      _ = 0 := Finset.sum_const_zero
  add_mem' := by
    intro u w hu hw v hv
    change (∑ i, (u i + w i)*(v i)^q) = 0
    calc
      _ = (∑ i, u i * (v i)^q) + ∑ i, w i*(v i)^q := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl (fun i _ => add_mul _ _ _)
      _ = 0 := by
        change pairHermitian q u v + pairHermitian q w v = 0
        rw [hu v hv,hw v hv,add_zero]
  smul_mem' := by
    intro a u hu v hv
    change (∑ i, (a*u i)*(v i)^q) = 0
    calc
      _ = a * ∑ i, u i * (v i)^q := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun i _ => mul_assoc _ _ _)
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


noncomputable def vandermonde {F : Type} [Field F] {n : ℕ} (k : ℕ) (β v : Fin n → F) :
    Matrix (Fin k) (Fin n) F :=
  Matrix.of fun i j => β j * v j ^ i.val

noncomputable def rowSpan {F : Type} [Field F] {n k : ℕ} (M : Matrix (Fin k) (Fin n) F) :
    Submodule F (Fin n → F) :=
  Submodule.span F (Set.range (fun i => M i))

def independentRows {F : Type} [Field F] {n k : ℕ} (M : Matrix (Fin k) (Fin n) F)
    (C : Submodule F (Fin n → F)) : Prop :=
  rowSpan M = C ∧ LinearIndependent F (fun i => M i)

def checks {F : Type} [Field F] {n r : ℕ} (H : Matrix (Fin r) (Fin n) F)
    (C : Submodule F (Fin n → F)) : Prop :=
  independentRows H (orthogonal 1 C)

def extension {F : Type} [Field F] {n r : ℕ} (H : Matrix (Fin r) (Fin n) F)
    (x : Fin n → F) (α : F) : Matrix (Fin (r+1)) (Fin (n+1)) F :=
  Matrix.of (fun i => Fin.lastCases (Fin.cons α x) (fun t => Fin.cons 0 (H t)) i)

noncomputable def hermitianGram {F : Type} [Field F] {r n : ℕ}
    (q : ℕ) (H : Matrix (Fin r) (Fin n) F) : Matrix (Fin r) (Fin r) F :=
  H * Matrix.of (fun i j => H j i ^ q)

set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  ∀ q : ℕ, IsPrimePow q → 2 < q →
    ∀ (F : Type) [Field F] [Fintype F], IsPrimePow (q^2) → Fintype.card F=q^2 →
    ∀ n k : ℕ, 1 ≤ n → n ≤ q^2 →
    ∀ γ w : Fin n → F, (∀ j, γ j ≠ 0) → Function.Injective w →
      let C := rowSpan (vandermonde k γ w)
      classicalParameters C k (n-k+1) → orthogonal q C ≤ C →
      ∃ β v : Fin n → F, (∀ j, β j ≠ 0) ∧ Function.Injective v ∧
        independentRows (vandermonde (n-k) β v) (orthogonal q C) ∧
        ∀ α : F, α ≠ 0 →
          let x := fun j => β j * (v j)^(n-k)
          α^(q+1) ≠ -pairHermitian q x x →
          let H' := extension (vandermonde (n-k) β v) x α
          (∃ D : Submodule F (Fin (n+1) → F),
            checks H' D ∧ classicalParameters D k (n-k+2)) ∧
          (hermitianGram q H').rank = 1 ∧
          mdsQuantum q (n+1) (2*(k:ℤ)-n) (n-k+2) 1 ∧
          mdsQuantum q (n+1) 1 (k+1) (2*(k:ℤ)-n-1)

end Audit.A2889s13
