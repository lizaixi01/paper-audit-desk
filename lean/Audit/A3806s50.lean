import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3806s50

open Finset Module Submodule
open scoped Classical

noncomputable def rankOf {F I : Type} [Field F] [Fintype I] {k : ℕ} (C : I → Fin k → F) (S : Finset I) : ℕ :=
  finrank F (Submodule.span F (C '' (S : Set I)))
def encode {F I : Type} [Field F] {k : ℕ} (C : I → Fin k → F) (v : Fin k → F) : I → F := fun i => C i ⬝ᵥ v
noncomputable def wt {F I : Type} [Field F] [Fintype I] (x : I → F) : ℕ := (univ.filter fun i => x i ≠ 0).card
def dist {F I : Type} [Field F] [Fintype I] {k : ℕ} (C : I → Fin k → F) (d : ℕ) : Prop := ∀ x : Fin k → F, x ≠ 0 → d ≤ wt (encode C x)
def exact {F I : Type} [Field F] [Fintype I] {k : ℕ} (C : I → Fin k → F) (d : ℕ) : Prop :=
  dist C d ∧ ∃ x, x ≠ 0 ∧ wt (encode C x)=d
def code {F I : Type} [Field F] [Fintype I] {k : ℕ} (C : I → Fin k → F) (d : ℕ) : Prop :=
  0 < k ∧ 0 < d ∧ rankOf C univ=k ∧ dist C d
def localAt {F I : Type} [Field F] [Fintype I] [DecidableEq I] {k : ℕ} (C : I → Fin k → F) (i : I) (r : ℕ) : Prop :=
  ∃ S : Finset I, i ∉ S ∧ S.card ≤ r ∧ C i ∈ Submodule.span F (C '' (S : Set I))
noncomputable def info {F I : Type} [Field F] [Fintype I] [DecidableEq I] {k : ℕ} (C : I → Fin k → F) (r : ℕ) : Prop :=
  rankOf C (univ.filter (fun i => localAt C i r))=k
def claim_1 : Prop := ∀ (F : Type) [Field F] [Fintype F] (I : Type) [Fintype I] [DecidableEq I]
  (k : ℕ) (C : I → Fin k → F), Function.Injective C → ∀ d r,
  code C d → exact C d → 0 < r → info C r → ¬ r ∣ k →
    ∃ (k' : ℕ) (J : Type) (_ : Fintype J) (_ : DecidableEq J) (D : J → Fin k' → F),
      k < k' ∧ Fintype.card J+k=Fintype.card I+k' ∧ Function.Injective D ∧ code D d ∧ exact D d ∧ info D r

end Audit.A3806s50
