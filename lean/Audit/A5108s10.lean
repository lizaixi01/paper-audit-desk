import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.Lattice.Fold

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A5108s10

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
  ∀ (n : ℕ) (f : (Fin n → Bool) → Bool) (T : Finset (Fin n)),
    let g := fun w => f (flip27 w T)
    sens27 f = sens27 g ∧ bs27 f = bs27 g

end Audit.A5108s10
