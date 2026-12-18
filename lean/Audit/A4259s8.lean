import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4259s8

private noncomputable def isRPartiteChain {V : Type} [DecidableEq V]
    {r : ℕ} (P : Fin r → Finset V) (C : Finset (Finset V)) : Prop :=
  (∀ i j : Fin r, i ≠ j → Disjoint (P i) (P j)) ∧
  (∀ A ∈ C, A ⊆ Finset.univ.biUnion P) ∧
  (∀ A ∈ C, ∀ i : Fin r, (A ∩ P i).card ≤ 1) ∧
  (∀ A ∈ C, ∀ B : Finset V, B ⊆ A → B ∈ C)

private noncomputable def isRPartiteMap {V W : Type} [DecidableEq V] [DecidableEq W]
    {r : ℕ} (F : Fin r → Finset V) (E : Fin r → Finset W) (γ : V → W) : Prop :=
  ∀ i : Fin r, ∀ v ∈ F i, γ v ∈ E i

private noncomputable def isChainHom {V W : Type} [DecidableEq V] [DecidableEq W]
    (J : Finset (Finset V)) (H : Finset (Finset W)) (γ : V → W) : Prop :=
  ∀ A ∈ J, A.image γ ∈ H

def claim_1 : Prop :=
  ∀ (r k : ℕ), 1 ≤ k →
    ∀ (V W : Type) [DecidableEq V] [DecidableEq W]
      (F : Fin r → Finset V) (E : Fin r → Finset W)
      (J : Finset (Finset V)) (H : Finset (Finset W)),
      isRPartiteChain F J →
      isRPartiteChain E H →
      (∀ A ∈ J, A.card ≤ k) →
      ∃ K : Finset (Finset V),
        isRPartiteChain F K ∧
        (∀ A ∈ K, A.card < k) ∧
        (∀ γ : V → W, isRPartiteMap F E γ →
          (isChainHom J H γ → isChainHom K H γ))

end Audit.A4259s8
