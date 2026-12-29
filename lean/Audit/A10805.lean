import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Rank

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10805

open Matrix
open scoped ComplexOrder

variable {K : ℕ} {M N d : Fin K → ℕ}

-- First index k is the receiver, second index j the transmitter.
abbrev IAChannel (M N : Fin K → ℕ) :=
  (k j : Fin K) → Matrix (Fin (N k)) (Fin (M j)) ℂ

abbrev IAFilters (A d : Fin K → ℕ) :=
  (k : Fin K) → Matrix (Fin (A k)) (Fin (d k)) ℂ

noncomputable def reciprocal (H : IAChannel M N) : IAChannel N M :=
  fun k j => (H j k)ᴴ

noncomputable def effective (H : IAChannel M N) (V : IAFilters M d)
    (U : IAFilters N d) (k j : Fin K) : Matrix (Fin (d k)) (Fin (d j)) ℂ :=
  (U k)ᴴ * H k j * V j

-- [REPAIR] L296 repeats UᴴU = I from L297. Read VᴴV = I for the reciprocal transmitter there, as required by the two filter definitions at L280–281 and their exchange at L304–306.
noncomputable def aligned (H : IAChannel M N) (d : Fin K → ℕ)
    (V : IAFilters M d) (U : IAFilters N d) : Prop :=
  (∀ k, (V k)ᴴ * V k = 1) ∧
  (∀ k, (U k)ᴴ * U k = 1) ∧
  (∀ k j, j ≠ k → effective H V U k j = 0) ∧
  (∀ k, (effective H V U k k).rank = d k)

noncomputable def feasible (H : IAChannel M N) (d : Fin K → ℕ) : Prop :=
  ∃ (V : IAFilters M d) (U : IAFilters N d), aligned H d V U


theorem reciprocal_effective (H : IAChannel M N) (V : IAFilters M d)
    (U : IAFilters N d) (k j : Fin K) :
    effective (reciprocal H) U V k j = (effective H V U j k)ᴴ := by
  unfold effective reciprocal
  rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]

theorem exchange_filters (H : IAChannel M N) (V : IAFilters M d)
    (U : IAFilters N d) :
    aligned H d V U ↔ aligned (reciprocal H) d U V := by
  constructor
  · rintro ⟨hV, hU, hcross, hdirect⟩
    refine ⟨hU, hV, ?_, ?_⟩
    · intro k j hjk
      rw [reciprocal_effective, conjTranspose_eq_zero]
      exact hcross j k (Ne.symm hjk)
    · intro k
      rw [reciprocal_effective, rank_conjTranspose]
      exact hdirect k
  · rintro ⟨hU, hV, hcross, hdirect⟩
    refine ⟨hV, hU, ?_, ?_⟩
    · intro k j hjk
      have h := hcross j k (Ne.symm hjk)
      rw [reciprocal_effective, conjTranspose_eq_zero] at h
      exact h
    · intro k
      have h := hdirect k
      rw [reciprocal_effective, rank_conjTranspose] at h
      exact h


-- [REPAIR] Allow empty user and antenna sets and zero stream counts. The feasibility equations use finite matrices and ranks only, so the same identities apply without division by a dimension.
-- [REPAIR] Make the filter exchange in L304–306 explicit as a pointwise equivalence in addition to existence. Swapping twice restores the same filters.
def claim_1 : Prop :=
  ∀ (K : ℕ) (M N d : Fin K → ℕ) (H : IAChannel M N),
    (∀ k, d k ≤ min (M k) (N k)) →
      ((∀ (V : IAFilters M d) (U : IAFilters N d),
        aligned H d V U ↔ aligned (reciprocal H) d U V) ∧
       (feasible H d ↔ feasible (reciprocal H) d))

theorem prove_claim_1 : claim_1 := by
  intro K M N d H _hd
  refine ⟨exchange_filters H, ?_, ?_⟩
  · rintro ⟨V, U, h⟩
    exact ⟨U, V, (exchange_filters H V U).mp h⟩
  · rintro ⟨U, V, h⟩
    exact ⟨V, U, (exchange_filters H V U).mpr h⟩

end Audit.A10805
