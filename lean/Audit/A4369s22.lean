import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4369s22

/-!
# Second formalisation of A4369.claim_22 (blind, from the printed paper only)

Source: Peng He and Xue-Ping Wang, 'Triangular norms on finite lattices',
arXiv:2412.04944v1, §2. The claim is the sentence immediately after
Definition 2.2: 'Specially, if `L` is an atomistic lattice and `B_x` is a
maximal independent subset of `A(x)` then `⋁ B_x = x` for any `x ∈ L`
(cf. [3]).'

Note on Definition 2.2: the printed text says 'for all `a ∈ L`', whereas the
standard Crawley–Dilworth definition (reference [3] of the paper) quantifies
over `a ∈ S`. The formalisation below uses `a ∈ S`; see REPORT.md for the
discussion and the other literal reading.
-/

/-- `A(x) = {a ∈ A(L) | a ≤ x}`: the atoms of `L` lying below `x` (§2). -/
def atomsBelow22 {L : Type*} [CompleteLattice L] (x : L) : Set L :=
  {a | IsAtom a ∧ a ≤ x}

/-- Definition 2.2 (Crawley–Dilworth independence, cf. [3]): `S` is independent
if every `a ∈ S` is disjoint from the join of the remaining elements,
`a ⊓ ⋁ (S \ {a}) = ⊥`. -/
def Independent22 {L : Type*} [CompleteLattice L] (S : Set L) : Prop :=
  ∀ a ∈ S, a ⊓ sSup (S \ {a}) = ⊥

/-- `B` is a maximal independent subset of `A`: `B ⊆ A`, `B` is independent,
and no strictly larger independent subset of `A` contains `B`. -/
def IsMaximalIndependentSubset22 {L : Type*} [CompleteLattice L]
    (B A : Set L) : Prop :=
  B ⊆ A ∧ Independent22 B ∧
    ∀ C : Set L, C ⊆ A → Independent22 C → B ⊆ C → C ⊆ B

/-- The spanning claim stated after Definition 2.2: if `L` is an atomistic
lattice and `B_x` is a maximal independent subset of `A(x)`, then
`⋁ B_x = x` for every `x ∈ L`. Atomisticity is Mathlib's `IsAtomistic`,
which by `CompleteLattice.isAtomistic_iff` is exactly Definition 2.1
(every element is the `sSup` of a set of atoms); the paper notes an
atomistic lattice is complete, so `L` is taken to be a complete lattice. -/
def claim_1 : Prop :=
  ∀ (L : Type*) [CompleteLattice L] [IsAtomistic L],
    ∀ x : L, ∀ Bx : Set L,
      IsMaximalIndependentSubset22 Bx (atomsBelow22 x) →
      sSup Bx = x

end Audit.A4369s22
