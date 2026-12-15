import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3782s6

noncomputable def twistedPolySet {F : Type*} [Field F] (k t h : ℕ) (hk : h < k)
    (η : F) : Set (Polynomial F) :=
  {f | ∃ a : Fin k → F,
    f = (∑ i : Fin k, Polynomial.monomial (i : ℕ) (a i))
      + Polynomial.monomial (k - 1 + t) (η * a ⟨h, hk⟩)}

noncomputable def tgrsCode {F : Type*} [Field F] (k n t h : ℕ) (hk : h < k)
    (α v : Fin n → F) (η : F) : Set (Fin n → F) :=
  {c | ∃ f ∈ twistedPolySet k t h hk η, ∀ i : Fin n, c i = v i * f.eval (α i)}

def codeDual {F : Type*} [Field F] (n : ℕ) (C : Set (Fin n → F)) :
    Set (Fin n → F) :=
  {c | ∀ d ∈ C, ∑ i : Fin n, c i * d i = 0}

def codeSelfDual {F : Type*} [Field F] (n : ℕ) (C : Set (Fin n → F)) : Prop :=
  C = codeDual n C

noncomputable def uVector {F : Type*} [Field F] {n : ℕ} (α : Fin n → F) (i : Fin n) : F :=
  ∏ j ∈ (Finset.univ : Finset (Fin n)).erase i, (α i - α j)⁻¹

noncomputable def sigmaCoeff {F : Type*} [Field F] {n : ℕ} (α : Fin n → F) (i : ℤ) : F :=
  if 0 ≤ i ∧ i ≤ (n : ℤ) then
    (-1 : F) ^ (n - i.toNat) *
      ∑ s ∈ (Finset.univ : Finset (Fin n)).powersetCard (n - i.toNat), ∏ j ∈ s, α j
  else 0

def claim_1 : Prop :=
  ∀ (F : Type*) (_ : Field F) (_ : Fintype F) (n k t h : ℕ) (α v : Fin n → F) (η : F),
    n = 2 * k → 4 ≤ k → 1 ≤ t → k - 1 + t ≤ n →
    (hk : h < k) → k ≤ Fintype.card F → Function.Injective α →
    (∀ i : Fin n, v i ≠ 0) → η ≠ 0 →
    let C := tgrsCode k n t h hk α v η
    let c1 : Prop := h + t = k
    let c2 : Prop := ∃ lam : F, lam ≠ 0 ∧ ∀ i : Fin n, (v i) ^ 2 / uVector α i = lam
    let c3 : Prop :=
      (∀ m : ℕ, 1 ≤ m → m ≤ t - 1 → sigmaCoeff α ((n : ℤ) - (m : ℤ)) = 0) ∧
      (2 : F) - η * sigmaCoeff α ((n : ℤ) - (2 * (t : ℤ) - 1)) = 0
    ((c1 ∧ c2 ∧ c3 → codeSelfDual n C) ∧
     (t ≤ h → codeSelfDual n C → c1 ∧ c2 ∧ c3))

end Audit.A3782s6
