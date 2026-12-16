import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2817s1

structure RootSystemData (E : Type*) [AddCommGroup E] [Module ℚ E] where
  Delta : Set E
  DeltaPlus : Set E
  DeltaPlus_subset : DeltaPlus ⊆ Delta
  simple : Set E
  short : Set E
  simpleShort : Set E
  simpleShort_def : simpleShort = simple ∩ short
  reflection : simpleShort → E ≃ₗ[ℚ] E
  reflection_Delta : ∀ i a, a ∈ Delta ↔ reflection i a ∈ Delta
  reflection_simpleShort : ∀ i a, a ∈ simpleShort → reflection i a ∈ simpleShort
  reflection_positive : ∀ i a, a ∈ Delta → a ∉ Delta ∩ AddSubgroup.closure simpleShort →
    a ∈ DeltaPlus → reflection i a ∈ DeltaPlus
  weylShort : Subgroup (E ≃ₗ[ℚ] E)
  weylShort_def : weylShort = Subgroup.closure {reflection i | i : simpleShort}

def RootSystemData.DeltaSh {E : Type*} [AddCommGroup E] [Module ℚ E]
    (R : RootSystemData E) : Set E :=
  R.Delta ∩ AddSubgroup.closure R.simpleShort

def RootSystemData.DeltaPlusSh {E : Type*} [AddCommGroup E] [Module ℚ E]
    (R : RootSystemData E) : Set E :=
  R.DeltaPlus ∩ R.DeltaSh

def claim_1 : Prop :=
  ∀ (E : Type*) [AddCommGroup E] [Module ℚ E]
    (R : RootSystemData E) (a : E) (w : R.weylShort),
    a ∈ R.DeltaPlus \ R.DeltaPlusSh →
      (w : E ≃ₗ[ℚ] E) a ∈ R.DeltaPlus \ R.DeltaPlusSh

end Audit.A2817s1
