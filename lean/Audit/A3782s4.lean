import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3782s4

open scoped BigOperators

def codeWords {F : Type} [Field F] {n : ℕ} (k t h : ℕ) (α v : Fin n → F) (η : F) :
    Set (Fin n → F) :=
  {c | ∃ a : Fin k → F, ∀ j, c j = v j * (∑ i : Fin k, a i * α j ^ (i : ℕ) +
    (if hh : h < k then η * a ⟨h,hh⟩ * α j ^ (k - 1 + t) else 0))}

def lagrangeWeight {F : Type} [Field F] {n : ℕ} (α : Fin n → F) (j : Fin n) : F :=
  ∏ i ∈ Finset.univ.erase j, (α j - α i)⁻¹

def moment {F : Type} [Field F] {n : ℕ} (α : Fin n → F) (r : ℕ) : F :=
  ∑ i : Fin n, lagrangeWeight α i * α i ^ (n - 1 + r)

def correction {F : Type} [Field F] {n : ℕ} (k t h : ℕ) (α : Fin n → F) (η : F) : F :=
  (∑ r ∈ Finset.Icc 1 (k-h-1), moment α r * moment α (k+t-h-1-r)) -
    η⁻¹ * (1 + η * moment α (k+t-h-1))

def parityEntry {F : Type} [Field F] {n : ℕ} (k t h : ℕ)
    (α v : Fin n → F) (η : F) (i : Fin (n-k)) (j : Fin n) : F :=
  let r := n-(k+t)
  (lagrangeWeight α j / v j) *
    if i.val < r then α j ^ i.val
    else if i.val = r then
      α j ^ (n-(h+1)) -
        (∑ m ∈ Finset.Icc 1 (k-h-1), moment α m * α j ^ (n-(h+1)-m)) +
        correction k t h α η * α j ^ r
    else α j ^ (n-(k+t-(i.val-r))) - moment α (i.val-r) * α j ^ r

set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] (n k t h : ℕ), 0 < t → 0 < k → h < k →
    k+t ≤ n → k ≤ Fintype.card F → ∀ (α v : Fin n → F),
    Function.Injective α → (∀ j, v j ≠ 0) → ∀ η : F, η ≠ 0 →
    ∀ c : Fin n → F, c ∈ codeWords k t h α v η ↔
      ∀ i : Fin (n-k), (∑ j : Fin n, parityEntry k t h α v η i j * c j) = 0

end Audit.A3782s4
