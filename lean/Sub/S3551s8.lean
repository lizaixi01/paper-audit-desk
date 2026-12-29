import Mathlib
import Audit.A3551
import Audit.A3551s8

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3551s8

open Audit.A3551 Audit.A3551s8

private theorem vec {j n : ℕ} (φ : Fin j × Bool ↪ Fin n) :
    octVec j n φ = octahedronVector n j φ := by
  funext e
  unfold octVec octahedronVector
  apply Finset.sum_congr rfl
  intro x _
  unfold octEdge octSign
  rw [Finset.card_filter]
  simp only [eq_comm]

private theorem image (j n : ℕ) : Set.range (octVec j n) = Octahedra n j := by
  ext v
  constructor
  · rintro ⟨φ, rfl⟩
    exact ⟨φ, φ.injective, vec φ⟩
  · rintro ⟨φ, hφ, rfl⟩
    exact ⟨⟨φ, hφ⟩, vec ⟨φ, hφ⟩⟩

private theorem zeroVec {j n : ℕ} (hj : 1 ≤ j) (v : KGraphVec j n) :
    Audit.A3551.IsNull j n v ↔ v ∈ NullVectors n j := by
  change _ ↔ Audit.A3551s8.IsNull n j v
  have he : ∀ f : Finset (Fin n), f.card + 1 = j →
      (∑ e : Ksub n j, if f ⊆ e.val ∧ f ≠ e.val then v e else 0) =
      (∑ e : Ksub n j, if f ⊆ e.val then v e else 0) := by
    intro f hf
    apply Finset.sum_congr rfl
    intro e _
    have hn : f ≠ e.val := by
      have := e.property
      intro h
      rw [h] at hf
      omega
    by_cases h : f ⊆ e.val
    · rw [if_pos ⟨h, hn⟩, if_pos h]
    · rw [if_neg (fun he => h he.1), if_neg h]
  constructor
  · intro h f hf
    rw [he f hf]
    exact h f (by omega)
  · intro h f hf
    have h' : f.card + 1 = j := by omega
    exact (he f h').symm.trans (h f h')

private theorem span (j n : ℕ) (v : KGraphVec j n) :
    v ∈ Submodule.span ℤ (Set.range (octVec j n)) ↔
    v ∈ AddSubgroup.closure (Octahedra n j) := by
  rw [image, ← Submodule.span_int_eq_addSubgroupClosure]
  rfl

theorem solution : Audit.A3551.claim_8 ↔ Audit.A3551s8.claim_1 := by
  constructor
  · intro h n j hj
    apply Set.ext
    intro v
    exact (span j n v).symm.trans ((h j n hj v).trans (zeroVec hj v))
  · intro h j n hj v
    exact (span j n v).trans ((Set.ext_iff.mp (h n j hj) v).trans (zeroVec hj v).symm)

end Sub.S3551s8
