import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3759s31

def paperNeighborhood {k h : ℕ} (G : Fin k → Fin h → Prop) (j : Fin h) : Set (Fin k) :=
  {i | G i j}

def paperGammaJ {k h : ℕ} (G : Fin k → Fin h → Prop)
    (J : Set (Fin h)) (I : Set (Fin k)) : Set (Fin h) :=
  {j | j ∈ J ∧ ∃ i ∈ I, G i j}

def paperPerfectMatching {k h : ℕ} (G : Fin k → Fin h → Prop)
    (I : Set (Fin k)) (J : Set (Fin h)) : Prop :=
  ∃ f : I → J, Function.Bijective f ∧ ∀ i : I, G i.1 (f i).1

def paperGeneralPosition {k h : ℕ} {F : Type} [Field F]
    (G : Fin k → Fin h → Prop) (c : Fin h → Fin k → F) : Prop :=
  (∀ I : Set (Fin k), ∀ J : Set (Fin h), paperPerfectMatching G I J →
    LinearIndependent F (fun j : J => fun i : I => c j.1 i.1)) ∧
  (∀ j : Fin h, Function.support (c j) = paperNeighborhood G j)

def paperSupp {k h : ℕ} {F : Type} [Field F]
    (c : Fin h → Fin k → F) : Set (Set (Fin k)) :=
  {S | ∃ v : Fin k → F,
    v ∈ Submodule.span F (Set.range c) ∧ Function.support v = S}

def claim_1 : Prop :=
  ∀ (k h n : ℕ) (F : Type) [Field F] [Fintype F],
    n = k + h → n ≤ Fintype.card F →
    ∀ (G : Fin k → Fin h → Prop) (c : Fin h → Fin k → F),
    paperGeneralPosition G c →
    paperSupp c = {S | ∃ J : Set (Fin h), ∃ I : Set (Fin k),
      S = (⋃ j ∈ J, paperNeighborhood G j) \ I ∧
      ∀ I' : Set (Fin k), I' ⊆ I →
        I'.ncard < (paperGammaJ G J I').ncard}

end Audit.A3759s31
