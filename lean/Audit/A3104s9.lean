import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3104s9

noncomputable def wt {F : Type} [Field F] {n : Nat} (v : Fin n → F) : Nat := by
  classical
  exact (Finset.univ.filter fun i => v i ≠ 0).card

def linCodeParams {F : Type} [Field F] {n : Nat} (k d : Nat)
    (C : Submodule F (Fin n → F)) : Prop :=
  Module.finrank F C = k ∧
  (∀ v : Fin n → F, v ∈ C → v ≠ 0 → d ≤ wt v) ∧
  (∃ v : Fin n → F, v ∈ C ∧ v ≠ 0 ∧ wt v = d)

noncomputable def euclidDual {F : Type} [Field F] {n : Nat}
    (C : Submodule F (Fin n → F)) : Submodule F (Fin n → F) where
  carrier := {v | ∀ w : Fin n → F, w ∈ C → ∑ i : Fin n, v i * w i = 0}
  add_mem' := by
    intro a b ha hb w hw
    have h1 : ∑ i : Fin n, (a + b) i * w i = ∑ i : Fin n, (a i * w i + b i * w i) := by
      apply Finset.sum_congr rfl
      intro i _
      simp [add_mul]
    rw [h1, Finset.sum_add_distrib, ha w hw, hb w hw, add_zero]
  zero_mem' := by
    intro w _
    simp
  smul_mem' := by
    intro t a ha w hw
    have h1 : ∑ i : Fin n, ((t • a) i) * w i = t * ∑ i : Fin n, a i * w i := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      simp [Pi.smul_apply, smul_eq_mul, mul_assoc]
    rw [h1, ha w hw, mul_zero]

noncomputable def polyOfVec {F : Type} [Field F] {n : Nat} (v : Fin n → F) : Polynomial F :=
  ∑ i : Fin n, Polynomial.C (v i) * Polynomial.X ^ (i.val)

def hasGenPoly {F : Type} [Field F] {n : Nat}
    (C : Submodule F (Fin n → F)) (g : Polynomial F) : Prop :=
  Polynomial.Monic g ∧ g ∣ Polynomial.X ^ n - 1 ∧
  (∀ v : Fin n → F, v ∈ C ↔ g ∣ polyOfVec v)

def rsCode {F : Type} [Field F] [Fintype F] {n : Nat} (r : Nat) (α : F)
    (C : Submodule F (Fin n → F)) : Prop :=
  1 ≤ r ∧ r ≤ n + 1 ∧
  linCodeParams (n - r + 1) r C ∧
  (∃ g : Polynomial F,
    g = ∏ i ∈ Finset.Icc 1 (r - 1), (Polynomial.X - Polynomial.C (α ^ i)) ∧
    hasGenPoly C g)

noncomputable def definingSet {F : Type} [Field F] (n : Nat) (α : F) (g : Polynomial F) :
    Finset Nat := by
  classical
  exact Finset.filter (fun i => Polynomial.eval (α ^ i) g = 0) (Finset.Icc 0 (n - 1))

def eaqeccExists {F : Type} [Field F] [Fintype F] (q N K D C : Int) : Prop :=
  (Fintype.card F : Int) = q ∧
  ∃ n k d c : Nat, (n : Int) = N ∧ (k : Int) = K ∧ (d : Int) = D ∧ (c : Int) = C

def claim_1 : Prop :=
  ∀ (q : Nat) (F : Type) [Field F] [Fintype F],
    (∃ p m : Nat, Nat.Prime p ∧ 0 < m ∧ p ^ m = q) → 3 < q → Fintype.card F = q →
    ∀ α : F,
      α ≠ 0 → α ^ (q - 1) = 1 →
      (∀ y : F, y ≠ 0 → ∃ i : Nat, i < q - 1 ∧ α ^ i = y) →
      ∀ n r k : Nat,
        n = q - 1 → 1 ≤ r → r ≤ n + 1 → k = n - r + 1 →
        ∀ C : Submodule F (Fin n → F), rsCode r α C →
          ∀ ℓ : Nat,
            (ℓ : Int) = (Module.finrank F C : Int) - (Module.finrank F (euclidDual C) : Int) →
            (∀ a : Nat, a < n → ∀ j : Nat, (a * q ^ j) % n = a) ∧
            (∃ D : Submodule F (Fin n → F), rsCode (k + 1) α D ∧ euclidDual C = D) ∧
            (((n : Rat) < 2 * (k : Rat)) ↔ ((r : Rat) < ((n : Rat) + 1) / 2)) ∧
            (((n : Rat) < 2 * (k : Rat)) → euclidDual C ≤ C) ∧
            (∀ g : Polynomial F, hasGenPoly C g →
              definingSet n α g = Finset.Icc 1 r →
              ∃ gd : Polynomial F, hasGenPoly (euclidDual C) gd ∧
                definingSet n α gd = Finset.Icc 1 (r - ℓ)) ∧
            (((n : Rat) < 2 * (k : Rat)) → euclidDual C ≤ C →
              ∀ c : Nat, c ≤ ℓ →
                ∃ d' : Nat, ((n : Int) - (k : Int) + 1) ≤ (d' : Int) ∧
                  eaqeccExists (F := F) (q : Int)
                    ((q : Int) + (c : Int) - 1)
                    (2 * (k : Int) + 1 - (q : Int))
                    (d' : Int)
                    (c : Int))

end Audit.A3104s9
