import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3755s41

open Finset

def hasOutsideSupport {F J : Type} [Field F] [DecidableEq J]
    (L : Submodule F (J → F)) (S : Finset J) : Prop :=
  ∀ v ∈ L, ∃ i, i ∉ S ∧ v i ≠ 0

def evaluatesDual {F J : Type} [Field F] [Fintype J] {m : ℕ}
    (G : J → Fin m → F) (L : Submodule F (J → F)) : Prop :=
  ∀ y : J → F, (∀ v ∈ L, ∑ j, v j * y j = 0) ↔
    ∃ x : Fin m → F, ∀ j, (∑ i, G j i * x i) = y j

noncomputable def rankOn {F J : Type} [Field F] {m : ℕ} (G : J → Fin m → F) (S : Finset J) : ℕ :=
  Module.finrank F (Submodule.span F (Set.range fun i : S => G i.val))

set_option maxHeartbeats 100000 in
set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] (J : Type) [Fintype J] [DecidableEq J]
    (m k : ℕ) (G : J → Fin m → F) (L : Submodule F (J → F)) (S : Finset J),
    S.card = k → evaluatesDual G L → rankOn G univ = m →
    (hasOutsideSupport L S ↔ ∃ T : Finset J, S ⊆ T ∧ rankOn G T = m ∧ T.card = m) ∧
    (hasOutsideSupport L S ↔ LinearIndependent F (fun i : S => G i.val))

end Audit.A3755s41
