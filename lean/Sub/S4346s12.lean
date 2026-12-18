import Audit.A4346
import Audit.A4346s12

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S4346s12

open Finset
open scoped symmDiff Classical

theorem toggleErase {n : ℕ} (i : Fin n) (A : Finset (Fin n)) (hi : i ∈ A) :
    Audit.A4346.toggle i A = A.erase i := by
  unfold Audit.A4346.toggle
  rw [Finset.symmDiff_def, Finset.sdiff_singleton_eq_erase,
    Finset.sdiff_eq_empty_iff_subset.mpr (Finset.singleton_subset_iff.mpr hi), Finset.union_empty]

theorem edgeBridge {n : ℕ} (f : Finset (Fin n) → ℝ) (i : Fin n) :
    (∑ A : Finset (Fin n), Audit.A4346.upward f i A) =
      ((Audit.A4346s12.transitions f i 1 (-1)).card : ℝ) := by
  let U : Finset (Finset (Fin n)) := univ.filter
    (fun A => i ∈ A ∧ f A = -1 ∧ f (Audit.A4346.toggle i A) = 1)
  have hs : (∑ A : Finset (Fin n), Audit.A4346.upward f i A) = (U.card : ℝ) := by
    unfold Audit.A4346.upward U
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hc : U.card = (Audit.A4346s12.transitions f i 1 (-1)).card := by
    refine Finset.card_bij' (s := U) (t := Audit.A4346s12.transitions f i 1 (-1))
      (fun A _ => A.erase i) (fun A _ => insert i A) ?_ ?_ ?_ ?_
    · intro A hA
      obtain ⟨hi,hp,ht⟩ := (mem_filter.mp hA).2
      unfold Audit.A4346s12.transitions
      refine mem_filter.mpr ⟨mem_univ _,notMem_erase _ _,?_,?_⟩
      · rw [← toggleErase i A hi]
        exact ht
      · rw [insert_erase hi]
        exact hp
    · intro A hA
      obtain ⟨hi,hl,hh⟩ := (mem_filter.mp hA).2
      have hi' : i ∈ insert i A := mem_insert_self _ _
      unfold U
      refine mem_filter.mpr ⟨mem_univ _,hi',hh,?_⟩
      rw [toggleErase i (insert i A) hi', erase_insert hi]
      exact hl
    · intro A hA
      exact insert_erase (mem_filter.mp hA).2.1
    · intro A hA
      exact erase_insert (mem_filter.mp hA).2.1
  rw [hs,hc]

theorem flipEdges {n : ℕ} (f : Finset (Fin n) → ℝ) (i : Fin n) :
    Audit.A4346s12.transitions (-f) i 1 (-1) = Audit.A4346s12.transitions f i (-1) 1 := by
  apply Finset.ext
  intro A
  unfold Audit.A4346s12.transitions
  rw [mem_filter, mem_filter]
  constructor
  · rintro ⟨hA,hi,hl,hh⟩
    exact ⟨hA,hi,neg_eq_iff_eq_neg.mp hl,neg_inj.mp hh⟩
  · rintro ⟨hA,hi,hl,hh⟩
    exact ⟨hA,hi,neg_eq_iff_eq_neg.mpr hl,neg_inj.mpr hh⟩

theorem plusBridge {n : ℕ} (f : Finset (Fin n) → ℝ) (i : Fin n) :
    Audit.A4346.displayedPlus f i = Audit.A4346s12.orientedInfluence f i (-1) 1 := by
  unfold Audit.A4346.displayedPlus Audit.A4346.posInf Audit.A4346s12.orientedInfluence
  rw [edgeBridge, flipEdges] <;> rfl

theorem minusBridge {n : ℕ} (f : Finset (Fin n) → ℝ) (i : Fin n) :
    Audit.A4346.displayedMinus f i = Audit.A4346s12.orientedInfluence f i 1 (-1) := by
  unfold Audit.A4346.displayedMinus Audit.A4346.posInf Audit.A4346s12.orientedInfluence
  rw [edgeBridge] <;> rfl

theorem meanBridge {n : ℕ} (f : Finset (Fin n) → ℝ) :
    Audit.A4346.coeff f ∅ = Audit.A4346s12.mean f := by
  unfold Audit.A4346.coeff Audit.A4346.volume Audit.A4346s12.mean
  apply congrArg (fun a : ℝ => a / (2 : ℝ)^n)
  apply Finset.sum_congr rfl
  intro A _
  rw [Audit.A4346.walsh, Finset.prod_empty, mul_one]

theorem firstBridge {n : ℕ} (f : Finset (Fin n) → ℝ) (i : Fin n) :
    Audit.A4346.coeff f {i} = Audit.A4346s12.firstLevel f i := by
  unfold Audit.A4346.coeff Audit.A4346.volume Audit.A4346s12.firstLevel
  apply congrArg (fun a : ℝ => a / (2 : ℝ)^n)
  apply Finset.sum_congr rfl
  intro A _
  rw [Audit.A4346.walsh, Finset.prod_singleton] <;> rfl

set_option maxHeartbeats 100000 in
theorem solution : Audit.A4346.claim_12 ↔ Audit.A4346s12.claim_1 := by
  unfold Audit.A4346.claim_12 Audit.A4346s12.claim_1
  constructor
  · intro h n f hf
    obtain ⟨h0,h1⟩ := h n f (fun A => (hf A).symm)
    refine ⟨?_,fun i => ?_⟩
    · rw [← meanBridge]
      exact h0
    · rw [← firstBridge, ← plusBridge, ← minusBridge]
      exact h1 i
  · intro h n f hf
    obtain ⟨h0,h1⟩ := h n f (fun A => (hf A).symm)
    refine ⟨?_,fun i => ?_⟩
    · rw [meanBridge]
      exact h0
    · rw [firstBridge, plusBridge, minusBridge]
      exact h1 i

end Sub.S4346s12
