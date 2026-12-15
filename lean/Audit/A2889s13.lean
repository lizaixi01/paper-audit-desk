import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2889s13

def PrimePower (q : ℕ) : Prop :=
  ∃ p r : ℕ, Nat.Prime p ∧ 0 < r ∧ q = p ^ r

def hermInner {F : Type} [Field F] [Fintype F] {n q : ℕ}
    (v w : Fin n → F) : F :=
  ∑ i, v i * (w i) ^ q

def hermFun {F : Type} [Field F] [Fintype F] {n q : ℕ}
    (w : Fin n → F) : (Fin n → F) →ₗ[F] F where
  toFun v := ∑ i, v i * (w i) ^ q
  map_add' := by
    intro a b
    simp only [Pi.add_apply]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  map_smul' := by
    intro c a
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring

def hermDual {F : Type} [Field F] [Fintype F] [DecidableEq F] {n q : ℕ}
    (C : Submodule F (Fin n → F)) : Submodule F (Fin n → F) :=
  ⨅ (w : Fin n → F) (_ : w ∈ C), LinearMap.ker (hermFun (q := q) w)

def weight {F : Type} [Field F] [DecidableEq F] [Fintype F] {n : ℕ}
    (v : Fin n → F) : ℕ :=
  (Finset.univ.filter fun i => v i ≠ 0).card

def IsMinDist {F : Type} [Field F] [DecidableEq F] [Fintype F] {n : ℕ}
    (C : Submodule F (Fin n → F)) (d : ℕ) : Prop :=
  (∀ v ∈ C, v ≠ 0 → d ≤ weight v) ∧ ∃ v ∈ C, v ≠ 0 ∧ weight v = d

def CodeParams {F : Type} [Field F] [DecidableEq F] [Fintype F] {n : ℕ}
    (C : Submodule F (Fin n → F)) (k d : ℕ) : Prop :=
  Module.finrank F C = k ∧ IsMinDist C d

def grsCode {F : Type} [Field F] [DecidableEq F] [Fintype F] {n : ℕ}
    (γ w : Fin n → F) (k : ℕ) : Submodule F (Fin n → F) :=
  Submodule.span F {v | ∃ j : Fin k, ∀ i, v i = γ i * (w i) ^ j.val}

def rowsSpan {F : Type} [Field F] [DecidableEq F] [Fintype F] {m n : ℕ}
    (H : Matrix (Fin m) (Fin n) F) : Submodule F (Fin n → F) :=
  Submodule.span F (Set.range fun i => fun j => H i j)

def dagMatrix {F : Type} [Field F] [DecidableEq F] [Fintype F] {m n q : ℕ}
    (A : Matrix (Fin m) (Fin n) F) : Matrix (Fin n) (Fin m) F :=
  Matrix.of fun i j => (A j i) ^ q

def xxd {F : Type} [Field F] [Fintype F] {n q : ℕ} (x : Fin n → F) : F :=
  ∑ i, x i * (x i) ^ q

def blockMatrix {F : Type} [Field F] [DecidableEq F] [Fintype F] {n k : ℕ}
    (H : Matrix (Fin (n - k)) (Fin n) F) (x : Fin n → F) (α : F) :
    Matrix (Fin (n - k + 1)) (Fin (n + 1)) F :=
  Matrix.of fun r c =>
    if hc : c = 0 then
      if r = Fin.last (n - k) then α else 0
    else if hr : r = Fin.last (n - k) then x (Fin.pred c hc)
    else H ⟨r.val, by
      have h1 : r.val < n - k + 1 := r.isLt
      have h2 : r.val ≠ n - k := by
        intro h
        apply hr
        apply Fin.eq_of_val_eq
        exact h
      omega⟩ (Fin.pred c hc)

structure EAQECC where
  phys : ℤ
  logi : ℤ
  dist : ℤ
  ent : ℤ
  base : ℕ

def HasMDSEAQECC (N K D C : ℤ) (q : ℕ) : Prop :=
  ∃ E : EAQECC, E.phys = N ∧ E.logi = K ∧ E.dist = D ∧ E.ent = C ∧ E.base = q

def claim_1 : Prop :=
  ∀ (q : ℕ) (F : Type) [Field F] [Fintype F] [DecidableEq F],
    PrimePower q → 2 < q → Fintype.card F = q ^ 2 →
    ∀ (n k : ℕ), 1 ≤ n → n ≤ q ^ 2 → k ≤ n →
      ∀ C : Submodule F (Fin n → F),
        CodeParams C k (n - k + 1) →
        (∃ γ w : Fin n → F, (∀ i, γ i ≠ 0) ∧ Function.Injective w ∧ C = grsCode γ w k) →
        hermDual (q := q) C ≤ C →
        ∃ β v : Fin n → F,
          (∀ j, β j ≠ 0) ∧ Function.Injective v ∧
          ∃ H : Matrix (Fin (n - k)) (Fin n) F,
            (∀ (i : Fin (n - k)) (j : Fin n), H i j = β j * (v j) ^ i.val) ∧
            rowsSpan H = hermDual (q := q) C ∧
            ∀ (x : Fin n → F) (α : F),
              x = (fun j => β j * (v j) ^ (n - k)) → α ≠ 0 →
              α ^ (q + 1) ≠ - xxd (q := q) x →
              ∃ H' : Matrix (Fin (n - k + 1)) (Fin (n + 1)) F,
                H' = blockMatrix H x α ∧
                ∃ C' : Submodule F (Fin (n + 1) → F),
                  CodeParams C' k (n - k + 2) ∧
                  C' = LinearMap.ker (Matrix.mulVecLin H') ∧
                  Matrix.rank (H' * dagMatrix (q := q) H') = 1 ∧
                  HasMDSEAQECC ((n : ℤ) + 1) (2 * (k : ℤ) - (n : ℤ))
                    ((n : ℤ) - (k : ℤ) + 2) 1 q ∧
                  HasMDSEAQECC ((n : ℤ) + 1) 1 ((k : ℤ) + 1)
                    (2 * (k : ℤ) - (n : ℤ) - 1) q

end Audit.A2889s13
