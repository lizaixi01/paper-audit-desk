import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A7483

def modelDeg {G : Type} [Group G] {H : Subgroup G} {r : ℕ}
    (gs : Fin r → G) (h : H) (i j : Fin r) : G :=
  (gs i)⁻¹ * (h : G) * (gs j)

def modelComp {F G : Type} [Field F] [Group G] [DecidableEq G] {H : Subgroup G} {r : ℕ}
    (gs : Fin r → G) (γ : G) : Submodule F (H × Fin r × Fin r → F) :=
  Submodule.span F
    {f | ∃ (h : H) (i j : Fin r), modelDeg gs h i j = γ ∧ f = Pi.single (h, i, j) 1}

def claim_2 : Prop :=
  ∀ (F G : Type) [Field F] [CharZero F] [IsAlgClosed F] [Group G] [Fintype G] [DecidableEq G]
    (H : Subgroup G) (r : ℕ) (gs : Fin r → G),
    (∀ i j : Fin r, Pi.single ((1 : H), i, j) (1 : F) ∈ modelComp (H := H) gs ((gs i)⁻¹ * gs j)) ∧
      (∀ i : Fin r, Pi.single ((1 : H), i, i) (1 : F) ∈ modelComp (H := H) gs (1 : G)) ∧
      (∑ i : Fin r, Pi.single ((1 : H), i, i) (1 : F)) ∈ modelComp (H := H) gs (1 : G)

theorem prove_claim_2 : claim_2 := by
  intro F G _ _ _ _ _ _ H r gs
  have hdiag : ∀ i : Fin r, Pi.single ((1 : H), i, i) (1 : F) ∈ modelComp (H := H) gs (1 : G) := by
    intro i
    have h : Pi.single ((1 : H), i, i) (1 : F) ∈ modelComp (H := H) gs ((gs i)⁻¹ * gs i) :=
      Submodule.subset_span ⟨1, i, i, by simp [modelDeg], rfl⟩
    rwa [inv_mul_cancel] at h
  exact ⟨fun i j => Submodule.subset_span ⟨1, i, j, by simp [modelDeg], rfl⟩, hdiag,
    Submodule.sum_mem _ (fun i _ => hdiag i)⟩

end Audit.A7483
