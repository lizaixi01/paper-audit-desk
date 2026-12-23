import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A9176

def codeOfMatrix {F : Type*} [Field F] {k n : ℕ}
    (G : Matrix (Fin k) (Fin n) F) : Submodule F (Fin n → F) :=
  Submodule.span F (Set.range (fun i => G i))

def IsEuclideanSO {F : Type*} [Field F] {k n : ℕ}
    (G : Matrix (Fin k) (Fin n) F) : Prop :=
  ∀ x ∈ codeOfMatrix G, ∀ y ∈ codeOfMatrix G,
    ∑ i : Fin n, x i * y i = 0

def uValue {F : Type*} [Field F] {n : ℕ}
    (alpha : Fin n → F) (i : Fin n) : F :=
  ∏ j ∈ Finset.univ.erase i, (alpha i - alpha j)⁻¹

def completeSymmetric {F : Type*} [Field F] {n : ℕ}
    (alpha : Fin n → F) (t : ℕ) : F :=
  ∑ e ∈ Finset.univ.filter (fun e : Fin n → Fin (t + 1) => ∑ i, (e i).val = t),
    ∏ i, alpha i ^ (e i).val

def twistedGeneratorGeneral {F : Type*} [Field F] {n k ell : ℕ}
    (alpha v : Fin n → F) (eta : Fin (ell + 1) → F) : Matrix (Fin k) (Fin n) F :=
  fun i j => v j * if i.val = k - 1 then
    alpha j ^ (k - 1) + ∑ t : Fin (ell + 1), eta t * alpha j ^ (k + t.val)
  else alpha j ^ i.val

def claim_1 : Prop :=
  ∀ (p m : ℕ), Nat.Prime p → 0 < m →
  ∀ (F : Type*) [Field F] [Fintype F] [DecidableEq F],
    Fintype.card F = p ^ m →
    ∀ (n k ell : ℕ) (alpha v : Fin n → F) (eta : Fin (ell + 1) → F),
      2 ≤ k → k ≤ n → 1 ≤ ell → n = 2 * k + ell + 1 →
      (∀ i j : Fin n, i ≠ j → alpha i ≠ alpha j) →
      (∀ i : Fin n, v i ≠ 0) →
      (∃ t : Fin (ell + 1), eta t ≠ 0) → eta ⟨ell, by omega⟩ ≠ 0 →
      (∃ lambda : F, lambda ≠ 0 ∧
        ∀ i : Fin n, lambda * uValue alpha i = v i ^ 2) →
      (∑ t : Fin (ell + 1), completeSymmetric alpha t.val *
        (∑ i : Fin (ell + 1), if h : t.val ≤ i.val then
          eta i * eta ⟨ell + t.val - i.val, by omega⟩ else 0)) = 0 →
      IsEuclideanSO (twistedGeneratorGeneral (n := n) (k := k) (ell := ell) alpha v eta)

end Audit.A9176
