import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3680s32

open Classical in
noncomputable def supp {k : ℕ} {F : Type*} [Field F] (v : Fin k → F) : Finset (Fin k) :=
  Finset.univ.filter (fun i => v i ≠ 0)

def elimination {k : ℕ} {J : Type*} (F : Type*) [Field F]
    (c : J → Fin k → F) (Γ : J → Finset (Fin k))
    (μ : J → F) (S : Finset J) (I : Finset (Fin k)) : Prop :=
  (∀ j, μ j ≠ 0 ↔ j ∈ S) ∧
  I = (S.biUnion Γ) \ (supp (∑ j ∈ S, μ j • c j)) ∧
  supp (∑ j ∈ S, μ j • c j) ⊆ S.biUnion Γ

def claim_1 : Prop :=
  ∀ (k : ℕ) (J : Type*) [Fintype J] (F : Type*) [Field F]
    (c : J → Fin k → F) (Γ : J → Finset (Fin k))
    (μ : J → F) (S : Finset J) (I : Finset (Fin k)),
    elimination F c Γ μ S I → I.card ≤ S.card - 1

end Audit.A3680s32
