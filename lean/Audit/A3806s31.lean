import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3806s31

universe u

open Classical

variable {k h : ℕ} {Fq : Type u} [Field Fq] [Fintype Fq]

noncomputable def supp (v : Fin k → Fq) : Finset (Fin k) :=
  Finset.univ.filter (fun i => v i ≠ 0)

noncomputable def nbrhd (G : Finset (Fin k × Fin h)) (j : Fin h) : Finset (Fin k) :=
  Finset.univ.filter (fun i => (i, j) ∈ G)

noncomputable def nbrhdLeft (G : Finset (Fin k × Fin h)) (I : Finset (Fin k)) : Finset (Fin h) :=
  Finset.univ.filter (fun j => ∃ i : Fin k, i ∈ I ∧ (i, j) ∈ G)

noncomputable def nbrhdTo (G : Finset (Fin k × Fin h)) (I : Finset (Fin k)) (J : Finset (Fin h)) : Finset (Fin h) :=
  nbrhdLeft G I ∩ J

noncomputable def supportsMatching (G : Finset (Fin k × Fin h)) (c : Fin h → Fin k → Fq) : Prop :=
  ∀ j, supp (c j) = nbrhd G j

noncomputable def perfectMatching (G : Finset (Fin k × Fin h)) (I : Finset (Fin h)) (J : Finset (Fin k)) : Prop :=
  ∃ f : {x // x ∈ I} → {x // x ∈ J}, Function.Bijective f ∧
    ∀ j : {x // x ∈ I}, ((f j : Fin k), (j : Fin h)) ∈ G

noncomputable def generalPosition (G : Finset (Fin k × Fin h)) (c : Fin h → Fin k → Fq) : Prop :=
  ∀ (I : Finset (Fin h)) (J : Finset (Fin k)), perfectMatching G I J →
    LinearIndependent Fq (fun (j : {x // x ∈ I}) =>
      (fun (i : {x // x ∈ J}) => c (j : Fin h) (i : Fin k)))

noncomputable def suppFamily (c : Fin h → Fin k → Fq) : Set (Finset (Fin k)) :=
  {S : Finset (Fin k) | ∃ v ∈ Submodule.span Fq (Set.range c), supp v = S}

def claim_1 : Prop :=
  ∀ (k h : ℕ) (Fq : Type u) [Field Fq] [Fintype Fq],
    Fintype.card Fq ≥ k + h →
    ∀ (G : Finset (Fin k × Fin h)) (c : Fin h → Fin k → Fq),
      supportsMatching G c →
      generalPosition G c →
      suppFamily c =
        {S : Finset (Fin k) |
          ∃ (J : Finset (Fin h)) (I : Finset (Fin k)),
            (∀ I' : Finset (Fin k), I' ⊆ I → (nbrhdTo G I' J).card > I'.card) ∧
            S = (J.biUnion (fun j => nbrhd G j)) \ I}

end Audit.A3806s31
