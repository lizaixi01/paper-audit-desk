import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10645s1

/-- An encoding G : (Fin M → F) → (Fin n → Fin α → F) has all-symbol repair locality r
    if every coded symbol i can be reconstructed from at most r other coded symbols. -/
def HasLocality {F : Type*} {n M α : ℕ}
    (G : (Fin M → F) → (Fin n → Fin α → F)) (r : ℕ) : Prop :=
  ∀ i : Fin n,
    ∃ (R : Finset (Fin n)) (g : (R → Fin α → F) → (Fin α → F)),
      i ∉ R ∧ R.card ≤ r ∧ ∀ x : Fin M → F, G x i = g (fun j => G x j.1)

/-- An encoding G can reconstruct the file from a subset S of coded symbols if the
    restriction map x ↦ (G x)|_S is injective (equivalently, full entropy H(Y_S) = M). -/
def CanReconstruct {F : Type*} {n M α : ℕ}
    (G : (Fin M → F) → (Fin n → Fin α → F)) (S : Finset (Fin n)) : Prop :=
  Function.Injective (fun (x : Fin M → F) (i : S) => G x i.1)

/-- An (n, r, d, M, α)-LRC over F: has all-symbol repair locality r, and minimum
    distance d (any n - d + 1 symbols reconstruct the file, while some n - d symbols
    cannot reconstruct the file). -/
def IsLRC {F : Type*} {n M α : ℕ}
    (G : (Fin M → F) → (Fin n → Fin α → F)) (r d : ℕ) : Prop :=
  HasLocality G r ∧
  (∀ S : Finset (Fin n), S.card = n - d + 1 → CanReconstruct G S) ∧
  (∃ S : Finset (Fin n), S.card = n - d ∧ ¬ CanReconstruct G S)

/-- Theorem 2 of arXiv:1206.3804v2:
    If (r + 1) divides n, r ≤ n - d, and d = n - ceil(M / α) - ceil(M / (r * α)) + 2,
    then over any sufficiently large finite field F there exists an (n, r, d, M, α)-LRC. -/
def claim_1 : Prop :=
  ∀ (n r d M α : ℕ),
    0 < n → 0 < r → 0 < M → 0 < α → 1 ≤ d → d ≤ n →
    (r + 1) ∣ n →
    r ≤ n - d →
    (d : ℤ) = (n : ℤ) - ⌈(M : ℚ) / (α : ℚ)⌉ - ⌈(M : ℚ) / ((r * α : ℕ) : ℚ)⌉ + 2 →
    ∃ q₀ : ℕ, ∀ (F : Type) [Field F] [Fintype F], q₀ ≤ Fintype.card F →
      ∃ G : (Fin M → F) → (Fin n → Fin α → F), IsLRC G r d

end Audit.A10645s1
