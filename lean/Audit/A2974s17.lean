import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2974s17

def M (m : ℕ) : Finset ℕ := Finset.Icc 1 m

noncomputable def T (m : ℕ) (F : Finset (Finset ℕ)) : ℕ :=
  sInf {k : ℕ | 1 ≤ k ∧ k ≤ m ∧ ∃ A ∈ F, A ⊆ M m ∧ A.card = k}

def memberCount (F : Finset (Finset ℕ)) (i : ℕ) : ℕ :=
  (F.filter (fun A => i ∈ A)).card

def S2Version (m : ℕ) (F : Finset (Finset ℕ)) : Prop :=
  m ≥ 2 ∧ T m F ≥ 2 →
    ∃ i ∈ M m, ∃ j ∈ M m, i ≠ j ∧
      2 * memberCount F i ≥ F.card ∧
      2 * memberCount F j ≥ F.card

def claim_1 : Prop :=
  ∀ (m : ℕ) (F : Finset (Finset ℕ)),
    F ⊆ (M m).powerset →
    (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) →
    F.biUnion id = M m →
    S2Version m F →
    ∃ i ∈ M m, 2 * memberCount F i ≥ F.card

end Audit.A2974s17
