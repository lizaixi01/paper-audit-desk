import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A6202

open Finset Polynomial

-- In U_{r+1,r+2} every proper subset is independent, and the only circuit is E.
def uniformIN (r : ℕ) : Finset (Finset (Fin (r+2))) :=
  univ.powerset.erase univ

-- e is the least element of an arbitrary ordering of E.
def uniformBC (r : ℕ) (e : Fin (r+2)) : Finset (Finset (Fin (r+2))) :=
  univ.powerset.filter fun S => ¬ univ.erase e ⊆ S

-- Grouping these terms by face size gives the defining f-to-h identity.
noncomputable def facePoly {n : ℕ} (faces : Finset (Finset (Fin n))) (d : ℕ) : ℤ[X] :=
  ∑ S ∈ faces, (X - 1) ^ (d - S.card)

def claim_1 : Prop :=
  ∀ (r : ℕ) (e : Fin (r+2)) (i : ℕ), 1 ≤ i → i ≤ r →
    (facePoly (uniformIN r) (r+1)).coeff (r+1-i) = 1 ∧
    (facePoly (uniformBC r e) (r+1)).coeff (r+1-i) = 1

theorem all_faces (n : ℕ) :
    facePoly (univ : Finset (Fin n)).powerset n = X ^ n := by
  have h := Finset.prod_add (fun _ : Fin n => (1 : ℤ[X])) (fun _ => X - 1) univ
  simp only [show (1 : ℤ[X]) + (X-1) = X by ring, prod_const, card_univ,
    Fintype.card_fin, one_pow, one_mul] at h
  rw [h, facePoly]
  refine sum_congr rfl fun S _ => ?_
  rw [card_sdiff_of_subset (subset_univ S), card_univ, Fintype.card_fin]

theorem uniform_poly (r : ℕ) :
    facePoly (uniformIN r) (r+1) = ∑ j ∈ range (r+2), X ^ j := by
  apply mul_right_cancel₀ (show (X : ℤ[X]) - 1 ≠ 0 by simpa using X_sub_C_ne_zero (1 : ℤ))
  rw [geom_sum_mul, ← all_faces, facePoly, facePoly, uniformIN, sum_mul]
  let E : Finset (Fin (r+2)) := univ
  have hE : E ∈ E.powerset := mem_powerset.mpr (Subset.rfl)
  rw [← add_sum_erase _ _ hE]
  have hc : E.card = r+2 := by simp [E]
  rw [hc, Nat.sub_self, pow_zero, add_sub_cancel_left]
  refine sum_congr rfl fun S hS => ?_
  have hlt : S.card < E.card := card_lt_card ⟨subset_univ S,
    fun h => (mem_erase.mp hS).1 (Subset.antisymm (subset_univ S) h)⟩
  rw [← pow_succ, show r+1-S.card+1 = r+2-S.card by omega]

theorem bc_faces (r : ℕ) (e : Fin (r+2)) :
    uniformBC r e = (uniformIN r).erase (univ.erase e) := by
  ext S
  simp only [uniformBC, uniformIN, mem_filter, mem_erase, mem_powerset,
    subset_univ, true_and, and_true]
  constructor
  · intro h
    exact ⟨fun he => h (by rw [he]), fun he => h (by rw [he]; exact subset_univ _)⟩
  · rintro ⟨hne, hneE⟩ hs
    apply hne
    symm
    apply eq_of_subset_of_card_le hs
    rw [card_erase_of_mem (mem_univ e)]
    have hlt := card_lt_card (show S ⊂ univ from ⟨subset_univ S,
      fun h => hneE (Subset.antisymm (subset_univ S) h)⟩)
    omega

theorem prove_claim_1 : claim_1 := by
  intro r e i hi hir
  have hin : (facePoly (uniformIN r) (r+1)).coeff (r+1-i) = 1 := by
    rw [uniform_poly, finsetSum_coeff]
    simp only [coeff_X_pow, sum_ite_eq, mem_range, ite_eq_left (show r+1-i < r+2 by omega)]
  refine ⟨hin, ?_⟩
  have he : univ.erase e ∈ uniformIN r := by
    exact mem_erase.mpr ⟨erase_ne_self.mpr (mem_univ e), mem_powerset.mpr (subset_univ _)⟩
  rw [bc_faces, facePoly, sum_erase_eq_sub he, card_erase_of_mem (mem_univ e),
    card_univ, Fintype.card_fin, show r+1-(r+2-1) = 0 by omega, pow_zero, coeff_sub]
  rw [coeff_one, ite_eq_right (show r+1-i ≠ 0 by omega), sub_zero]
  exact hin

end Audit.A6202
