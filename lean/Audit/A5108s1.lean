import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.Lattice.Fold

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A5108s1

open scoped Classical

def flip27 {n : ℕ} (w : Fin n → Bool) (B : Finset (Fin n)) : Fin n → Bool :=
  fun i => if i ∈ B then !(w i) else w i

def single27 {n : ℕ} (f : (Fin n → Bool) → Bool) (w : Fin n → Bool) : ℕ :=
  (Finset.univ.filter (fun i : Fin n => f w ≠ f (flip27 w {i}))).card

def allowed27 {n : ℕ} (f : (Fin n → Bool) → Bool) (w : Fin n → Bool)
    (F : Finset (Finset (Fin n))) : Prop :=
  (∀ A ∈ F, f w ≠ f (flip27 w A)) ∧
  ∀ A ∈ F, ∀ B ∈ F, A ≠ B → Disjoint A B

noncomputable def block27 {n : ℕ} (f : (Fin n → Bool) → Bool) (w : Fin n → Bool) : ℕ :=
  (Finset.univ.filter (allowed27 f w)).sup Finset.card

noncomputable def sens27 {n : ℕ} (f : (Fin n → Bool) → Bool) : ℕ :=
  Finset.univ.sup (single27 f)

noncomputable def bs27 {n : ℕ} (f : (Fin n → Bool) → Bool) : ℕ :=
  Finset.univ.sup (block27 f)

def claim_1 : Prop :=
  ∀ n : ℕ, (∃ k : ℕ, n = 2 * k) → (∃ a : ℕ, n = a ^ 2) →
    ∃ f : (Fin n → Bool) → Bool, 2 * bs27 f = sens27 f ^ 2 ∧ sens27 f ^ 2 = n

end Audit.A5108s1
