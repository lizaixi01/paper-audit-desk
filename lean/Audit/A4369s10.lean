import Mathlib.Order.Atoms
import Mathlib.Order.CompleteBooleanAlgebra

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4369s10

abbrev Atomistic (L : Type*) [CompleteLattice L] : Prop :=
  ∀ x : L, ∃ S : Set L, (∀ a ∈ S, IsAtom a) ∧ sSup S = x

def IsTNorm {L : Type*} [LE L] (top : L) (T : L → L → L) : Prop :=
  (∀ a b c : L, a ≤ b → T c a ≤ T c b) ∧
  (∀ a b : L, T a b = T b a) ∧
  (∀ a b c : L, T a (T b c) = T (T a b) c) ∧
  (∀ a : L, T a top = a)

abbrev CL (L : Type*) [CompleteLattice L] := {x : L // x = ⊥ ∨ x = ⊤ ∨ IsAtom x}

def topC (L : Type*) [CompleteLattice L] : CL L := ⟨⊤, Or.inr (Or.inl rfl)⟩

noncomputable def Talpha (L : Type*) [CompleteLattice L] (α : Set L) (x y : CL L) : CL L := by
  classical
  exact if h : x.1 = ⊤ ∨ y.1 = ⊤ then
    ⟨x.1 ⊓ y.1, by
      rcases h with hx | hy
      · rw [hx, top_inf_eq]; exact y.2
      · rw [hy, inf_top_eq]; exact x.2⟩
  else if x.1 = y.1 ∧ x.1 ∈ α then x
  else ⟨⊥, Or.inl rfl⟩

noncomputable def kappa (L : Type*) [CompleteLattice L] (x : L) : Set (CL L) :=
  {u : CL L | u.1 ≠ ⊥ ∧ u.1 ≤ x}

noncomputable def overline (L : Type*) [CompleteLattice L]
    (T : CL L → CL L → CL L) (x y : L) : L :=
  sSup {z : L | ∃ u : CL L, u ∈ kappa L x ∧ ∃ v : CL L, v ∈ kappa L y ∧ z = (T u v).1}

abbrev Tgen (L : Type*) [CompleteLattice L] :=
  {f : L → L → L // IsTNorm (⊤ : L) f ∧
    ∃ T : CL L → CL L → CL L, IsTNorm (topC L) T ∧ f = overline L T}

def claim_1 : Prop :=
  ∀ (L : Type*) [CompleteBooleanAlgebra L], IsAtomistic L →
    Nonempty (Tgen L ≃o L)

end Audit.A4369s10
