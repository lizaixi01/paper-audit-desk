import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3307s52

def IsUltrafilterNat (p : Set (Set ℕ)) : Prop :=
  p.Nonempty ∧
  (∀ A B : Set ℕ, A ∈ p → B ∈ p → A ∩ B ∈ p) ∧
  (∀ A B : Set ℕ, A ∈ p → A ⊆ B → B ∈ p) ∧
  (∀ A : Set ℕ, A ∈ p ↔ (Set.univ \ A) ∉ p)

def betaNat : Type :=
  { p : Set (Set ℕ) // IsUltrafilterNat p }

def principalEmb (n : ℕ) : betaNat :=
  ⟨{ A : Set ℕ | n ∈ A }, by
    refine ⟨⟨Set.univ, Set.mem_univ n⟩, ?_, ?_, ?_⟩
    · intro A B hA hB
      exact ⟨hA, hB⟩
    · intro A B hA hsub
      exact hsub hA
    · intro A
      constructor
      · intro h hmem
        exact hmem.2 h
      · intro h
        exact Classical.byContradiction (fun hna => h ⟨Set.mem_univ n, hna⟩)⟩

def clSet (A : Set ℕ) : Set betaNat :=
  { p : betaNat | A ∈ p.1 }

def betaNatTopology : TopologicalSpace betaNat :=
  TopologicalSpace.generateFrom (Set.range clSet)

def IsOpenBeta (U : Set betaNat) : Prop :=
  @IsOpen betaNat betaNatTopology U

def claim_1 : Prop :=
  (∀ U : Set betaNat, IsOpenBeta U → ∀ x : betaNat, x ∈ U →
    ∃ A : Set ℕ, x ∈ clSet A ∧ clSet A ⊆ U) ∧
  @CompactSpace betaNat betaNatTopology ∧
  @T2Space betaNat betaNatTopology ∧
  (∀ A B : Set ℕ, clSet A ∩ clSet B = clSet (A ∩ B)) ∧
  Function.Injective principalEmb ∧
  @Dense betaNat betaNatTopology (Set.range principalEmb)

end Audit.A3307s52
