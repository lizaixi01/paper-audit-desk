import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2889s19

noncomputable def wt {F : Type} [Field F] {n : ℕ} (v : Fin n → F) : ℕ :=
  (@Finset.filter (Fin n) (fun i => v i ≠ 0) (Classical.decPred _) Finset.univ).card

noncomputable def minDist {F : Type} [Field F] {n : ℕ} (C : Submodule F (Fin n → F)) : ℕ :=
  sInf {m | ∃ v ∈ C, v ≠ 0 ∧ wt v = m}

def hermDot {F : Type} [Field F] (q : ℕ) {n : ℕ} (v w : Fin n → F) : F :=
  ∑ i, v i * (w i) ^ q

def dualH {F : Type} [Field F] (q : ℕ) {n : ℕ} (C : Submodule F (Fin n → F)) :
    Submodule F (Fin n → F) where
  carrier := {v | ∀ w ∈ C, hermDot q v w = 0}
  zero_mem' := by
    intro w hw
    simp [hermDot]
  add_mem' := by
    intro a b ha hb w hw
    have h : hermDot q (a + b) w = hermDot q a w + hermDot q b w := by
      simp [hermDot, add_mul, Finset.sum_add_distrib]
    rw [h, ha w hw, hb w hw, add_zero]
  smul_mem' := by
    intro c v hv w hw
    have h : hermDot q (c • v) w = c * hermDot q v w := by
      simp [hermDot, Finset.mul_sum, mul_assoc]
    rw [h, hv w hw, mul_zero]

def hullH {F : Type} [Field F] (q : ℕ) {n : ℕ} (C : Submodule F (Fin n → F)) :
    Submodule F (Fin n → F) := C ⊓ dualH q C

def EAQECCExists (F : Type) [Field F] (q n : ℕ) (k d c : ℤ) : Prop :=
  ∃ C : Submodule F (Fin n → F),
    ((Module.finrank F (hullH q C) : ℤ) + k = (Module.finrank F C : ℤ)) ∧
    ((Module.finrank F (hullH q C) : ℤ) + c + (Module.finrank F C : ℤ) = (n : ℤ)) ∧
    ((minDist C : ℤ) = d) ∧
    ((n : ℤ) + c - k = 2 * (d - 1))

def claim_1 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] (q n k : ℕ),
    (∃ p e : ℕ, p.Prime ∧ q = p ^ e) ∧
    2 < q ∧
    Fintype.card F = q ^ 2 ∧
    (∃ r : ℕ, 1 ≤ r ∧ r ≤ q + 1 ∧
      (n = (q - 1) * r ∨ n = (q - 1) * r + 1) ∧ Nat.gcd n q = 1) ∧
    q - 1 ≤ k ∧ k < 2 * (q - 1) →
    ∃ C₁ C₂ : Submodule F (Fin n → F),
      (Module.finrank F C₁ : ℤ) = (k : ℤ) ∧
      (minDist C₁ : ℤ) = (n : ℤ) - (k : ℤ) + 1 ∧
      (Module.finrank F C₂ : ℤ) = (n : ℤ) - (k : ℤ) ∧
      (minDist C₂ : ℤ) = (k : ℤ) + 1 ∧
      (Module.finrank F (hullH q C₁) : ℤ) = (k : ℤ) - 2 ∧
      (Module.finrank F (hullH q C₂) : ℤ) = (k : ℤ) - 2 ∧
      EAQECCExists F q n 2 ((n : ℤ) - (k : ℤ) + 1) ((n : ℤ) - 2 * (k : ℤ) + 2) ∧
      EAQECCExists F q n ((n : ℤ) - 2 * (k : ℤ) + 2) ((k : ℤ) + 1) 2

end Audit.A2889s19
