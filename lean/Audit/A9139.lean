import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A9139

def emgrsWord {F : Type} [Field F] {n k : ℕ} (hk : 2 ≤ k)
    (alpha : Fin (n - 1) → F) (v : Fin (n + 1) → F) (eta : F)
    (c : Fin k → F) : Fin (n + 1) → F := fun j =>
  if hj : j.val < n - 1 then
    v j * ∑ i : Fin k, c i * alpha ⟨j.val, hj⟩ ^ i.val
  else if hj : j.val = n - 1 then
    v j * (c ⟨0, by omega⟩ + eta * c ⟨1, by omega⟩)
  else
    v j * c ⟨k - 1, by omega⟩

noncomputable def emgrsCode {F : Type} [Field F] [Fintype F] {n k : ℕ} (hk : 2 ≤ k)
    (alpha : Fin (n - 1) → F) (v : Fin (n + 1) → F) (eta : F) : Finset (Fin (n + 1) → F) := by
  classical
  exact Finset.univ.image (emgrsWord hk alpha v eta)

noncomputable def emgrsWeight {F : Type} [Fintype F] [Zero F] {n : ℕ} (w : Fin (n + 1) → F) : ℕ := by
  classical
  exact (Finset.univ.filter fun j : Fin (n + 1) => w j ≠ (0 : F)).card

def emgrsIsNMDS {F : Type} [Field F] [Fintype F] {n k : ℕ} (hk : 2 ≤ k)
    (alpha : Fin (n - 1) → F) (v : Fin (n + 1) → F) (eta : F) : Prop :=
  (∀ w ∈ emgrsCode hk alpha v eta, w ≠ 0 → n + 1 - k ≤ emgrsWeight w) ∧
  (∃ w ∈ emgrsCode hk alpha v eta, w ≠ 0 ∧ emgrsWeight w = n + 1 - k)

def emgrsIsMDS {F : Type} [Field F] [Fintype F] {n k : ℕ} (hk : 2 ≤ k)
    (alpha : Fin (n - 1) → F) (v : Fin (n + 1) → F) (eta : F) : Prop :=
  ∀ w ∈ emgrsCode hk alpha v eta, w ≠ 0 → n + 2 - k ≤ emgrsWeight w

def claim_1 : Prop :=
  ∀ (q n k : ℕ) (F : Type) [Field F] [Fintype F],
    Fintype.card F = q → ∀ (hk : 2 ≤ k), k ≤ n → n ≤ q →
    ∀ (alpha : Fin (n - 1) → F) (v : Fin (n + 1) → F) (eta : F),
      Function.Injective alpha → (∀ i, alpha i ≠ 0) → (∀ i, v i ≠ 0) →
      (emgrsIsMDS (n := n) (k := k) hk alpha v eta ∨
        emgrsIsNMDS (n := n) (k := k) hk alpha v eta)

end Audit.A9139
