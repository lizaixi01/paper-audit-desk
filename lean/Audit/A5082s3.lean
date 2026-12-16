import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Order.Fin.Basic

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A5082s3

noncomputable def faceSum {V : Type} {m : ℕ}
    (f : (Fin m → V) → ℝ) (v : Fin (m+1) → V) : ℝ :=
  ∑ j : Fin (m+1), (-1 : ℝ) ^ j.val * f (v ∘ j.succAbove)


abbrev Forms (V : Type) (d : ℕ) := (Fin d → V) → ℝ

def valid {V : Type} (K : Set (Set V)) {d : ℕ} (f : Forms V d) : Prop :=
  (∀ v, (d = 0 ∨ ¬ Function.Injective v ∨ Set.range v ∉ K) → f v = 0) ∧
  ∀ v (σ : Equiv.Perm (Fin d)), f (v ∘ σ) = ((Equiv.Perm.sign σ : ℤˣ) : ℤ) • f v

def ipOn {V : Type} (K : Set (Set V)) (d : ℕ) (B : Forms V d → Forms V d → ℝ) : Prop :=
  (∀ f g, valid K f → valid K g → B f g = B g f) ∧
  (∀ f g h, valid K f → valid K g → valid K h → B (f + g) h = B f h + B g h) ∧
  (∀ (a : ℝ) f g, valid K f → valid K g → B (a • f) g = a * B f g) ∧
  ∀ f, valid K f → f ≠ 0 → 0 < B f f

noncomputable def delta {V : Type} (K : Set (Set V)) {d : ℕ} (f : Forms V d) :
    Forms V (d+1) := by
  classical
  exact fun v => if Function.Injective v ∧ Set.range v ∈ K then faceSum f v else 0

def adj {V : Type} (K : Set (Set V)) {d : ℕ}
    (B : Forms V d → Forms V d → ℝ) (C : Forms V (d+1) → Forms V (d+1) → ℝ)
    (A : Forms V (d+1) → Forms V d) : Prop :=
  ∀ g, valid K g → valid K (A g) ∧ ∀ f, valid K f → B f (A g) = C (delta K f) g

/-- Theorem 4.7. Arity d represents degree d-1, with zero space in arity zero. -/
def claim_1 : Prop :=
  ∀ (V : Type) [Fintype V] (K : Set (Set V)),
    (∀ x : V, {x} ∈ K) →
    (∀ s ∈ K, ∀ t : Set V, t.Nonempty → t ⊆ s → t ∈ K) →
    ∀ (k : ℕ) (B : (d : ℕ) → Forms V d → Forms V d → ℝ),
    (∀ d, ipOn K d (B d)) →
    ∀ (A : Forms V (k+1) → Forms V k) (C : Forms V (k+2) → Forms V (k+1)),
    adj K (B k) (B (k+1)) A → adj K (B (k+1)) (B (k+2)) C →
    let L := fun f => C (delta K f) + delta K (A f)
    (∀ f, valid K f → ∃ (u : Forms V k) (h : Forms V (k+1)) (z : Forms V (k+2)),
      valid K u ∧ valid K h ∧ valid K z ∧ L h = 0 ∧ f = delta K u + h + C z) ∧
    (∀ (u : Forms V k) h z, valid K u → valid K h → valid K z → L h = 0 →
      B (k+1) (delta K u) h = 0 ∧ B (k+1) (delta K u) (C z) = 0 ∧ B (k+1) h (C z) = 0) ∧
    ∀ f, valid K f → (L f = 0 ↔ delta K f = 0 ∧ A f = 0)

end Audit.A5082s3
