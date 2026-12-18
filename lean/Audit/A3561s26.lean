import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3561s26

open scoped Pointwise
open Classical

abbrev Edges (V : Type) := Finset (Finset V)

def validClutter {V : Type} [DecidableEq V] (C : Edges V) : Prop :=
  (∀ e ∈ C, e.Nonempty) ∧ ∀ e ∈ C, ∀ f ∈ C, e ⊆ f → e=f

def covers {V : Type} [DecidableEq V] (C : Edges V) (S : Finset V) : Prop :=
  ∀ e ∈ C, (S ∩ e).Nonempty

def minimalCover {V : Type} [DecidableEq V] (C : Edges V) (S : Finset V) : Prop :=
  covers C S ∧ ∀ T, covers C T → T ⊆ S → T=S

noncomputable def variableIdeal {V : Type} (K : Type) [Field K] (S : Finset V) :
    Ideal (MvPolynomial V K) :=
  Ideal.span ((fun v : V => (MvPolynomial.X v : MvPolynomial V K)) '' (S : Set V))

noncomputable def coverIdeal {V : Type} [DecidableEq V] (K : Type) [Field K] (C : Edges V) :
    Ideal (MvPolynomial V K) :=
  Ideal.span ((fun S : Finset V => ∏ v ∈ S, (MvPolynomial.X v : MvPolynomial V K)) ''
    {S : Finset V | covers C S})

noncomputable def edgeIdeal {V : Type} [DecidableEq V] (K : Type) [Field K] (C : Edges V) :
    Ideal (MvPolynomial V K) :=
  Ideal.span ((fun S : Finset V => ∏ v ∈ S, (MvPolynomial.X v : MvPolynomial V K)) ''
    (C : Set (Finset V)))

def associated {V : Type} {K : Type} [Field K] (I P : Ideal (MvPolynomial V K)) (t : ℕ) : Prop :=
  P ∈ associatedPrimes (MvPolynomial V K) (MvPolynomial V K ⧸ I^t)

instance {V : Type} [DecidableEq V] (C : Edges V) : DecidablePred (covers C) := by
  intro S
  unfold covers
  infer_instance

private theorem wholeCovers {V : Type} [Fintype V] [DecidableEq V] (C : Edges V)
    (h : ∀ e ∈ C, e.Nonempty) : covers C Finset.univ := by
  intro e he
  obtain ⟨v,hv⟩ := h e he
  exact ⟨v,Finset.mem_inter.mpr ⟨Finset.mem_univ _,hv⟩⟩

def minCoverCard {V : Type} [Fintype V] [DecidableEq V] (C : Edges V)
    (h : ∀ e ∈ C, e.Nonempty) : ℕ :=
  ((Finset.univ.filter (covers C)).image Finset.card).min'
    (Finset.Nonempty.image ⟨Finset.univ,Finset.mem_filter.mpr ⟨Finset.mem_univ _,wholeCovers C h⟩⟩ _)

def matchingCard {V : Type} [DecidableEq V] (C : Edges V) : ℕ :=
  (C.powerset.filter (fun M => ∀ e ∈ M, ∀ f ∈ M, e ≠ f → Disjoint e f)).sup Finset.card

noncomputable def transformed {V : Type} [DecidableEq V] (C : Edges V) (D L : Finset V) : Edges V :=
  (C.filter (fun e => Disjoint e D)).image (fun e => e \ L)

noncomputable def minorEdges {V : Type} [DecidableEq V] (C : Edges V) (D L : Finset V) :
    Edges {v : V // v ∉ D ∧ v ∉ L} :=
  let raw := transformed C D L
  (raw.filter (fun f => ∀ g ∈ raw, g ⊆ f → g=f)).image
    (fun f => f.preimage Subtype.val (fun _ _ _ _ h => Subtype.ext h))

private theorem minorNonempty {V : Type} [DecidableEq V] (C : Edges V) (D L : Finset V)
    (hL : ∀ e ∈ C, ¬ e ⊆ L) : ∀ e ∈ minorEdges C D L, e.Nonempty := by
  intro e he
  obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp he
  have hraw := (Finset.mem_filter.mp hf).1
  obtain ⟨g,hg,rfl⟩ := Finset.mem_image.mp hraw
  obtain ⟨hgC,hgD⟩ := Finset.mem_filter.mp hg
  obtain ⟨v,hv⟩ := Finset.sdiff_nonempty.mpr (hL g hgC)
  have hv' := Finset.mem_sdiff.mp hv
  exact ⟨⟨v,Finset.disjoint_left.mp hgD hv'.1,hv'.2⟩,Finset.mem_preimage.mpr hv⟩

def packingProperty {V : Type} [Fintype V] [DecidableEq V] (C : Edges V) : Prop :=
  ∀ D L : Finset V, ∀ hL : ∀ e ∈ C, ¬ e ⊆ L,
    minCoverCard (minorEdges C D L) (minorNonempty C D L hL) = matchingCard (minorEdges C D L)

def normallyTorsionFree {V : Type} [Fintype V] [DecidableEq V] {K : Type} [Field K]
    (I : Ideal (MvPolynomial V K)) : Prop :=
  I ≠ ⊤ ∧ ∀ t : ℕ, 1 ≤ t →
    associatedPrimes (MvPolynomial V K) (MvPolynomial V K ⧸ I^t) ⊆
    associatedPrimes (MvPolynomial V K) (MvPolynomial V K ⧸ I)

def unmixed {V : Type} [Fintype V] [DecidableEq V] (C : Edges V) : Prop :=
  ∀ S T, minimalCover C S → minimalCover C T → S.card=T.card

set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (K : Type) [Field K] (C : Edges V),
    validClutter C →
    (∀ D L : Finset V, (∀ e ∈ C, ¬ e ⊆ L) →
      D.Nonempty ∨ L.Nonempty → normallyTorsionFree (edgeIdeal K (minorEdges C D L))) →
    let I := edgeIdeal K C
    let b := matchingCard C
    let m := variableIdeal K (Finset.univ : Finset V)
    (∀ t : ℕ, 1 ≤ t → t ≤ b → ¬ associated I m t) ∧
    (¬ packingProperty C → associated I m (b+1)) ∧
    (unmixed C → packingProperty C → normallyTorsionFree I)

end Audit.A3561s26
