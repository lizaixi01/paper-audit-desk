import Audit.A4336
import Audit.A4336s16

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S5530

open Audit.A4336 Audit.A4336s16 Matrix Finset
open scoped Classical

variable {V W : Type}

def trimE (E : V → V → Prop) : V → V → Prop := fun u v => u ≠ v ∧ E u v

theorem cleanE (E : V → V → Prop) : ∀ x, ¬trimE E x x :=
  fun _ h => h.1 rfl

theorem matTrim [Fintype V] [DecidableEq V] (E : V → V → Prop) :
    hermAdj E = herm (trimE E) := by
  ext u v
  by_cases e : u = v
  · subst v
    simp [hermAdj,herm,trimE]
  · by_cases h : E u v <;> by_cases k : E v u <;>
      simp [hermAdj,herm,trimE,e,Ne.symm e,h,k]

theorem matClean [Fintype V] [DecidableEq V] {E : V → V → Prop} (h : ∀ x, ¬ E x x) :
    hermAdj E = herm E := by
  rw [matTrim]
  congr 1
  funext u v
  exact propext ⟨And.right,fun k => ⟨fun e => h u (e ▸ k), k⟩⟩

theorem rad36 [Fintype V] [DecidableEq V] {E F : V → V → Prop}
    (e : hermAdj E = herm F) : Audit.A4336.spectralRadius (hermAdj E) = rad (herm F) := by
  unfold Audit.A4336.spectralRadius rad
  cases Subsingleton.elim (fun x y : V => Classical.propDecidable (x = y)) (inferInstance : DecidableEq V)
  rw [e]
  congr 1
  ext r
  exact ⟨fun ⟨z,h,k⟩ => ⟨z,h,k.symm⟩,fun ⟨z,h,k⟩ => ⟨z,h,k.symm⟩⟩

theorem big36 [Fintype V] [DecidableEq V] {E F : V → V → Prop}
    (e : hermAdj E = herm F) (h : 0 < Fintype.card V) :
    largestEigenvalue (hermAdj E) = hs F ⟨0,h⟩ := by
  have t := hermAdj_hermitian E
  unfold largestEigenvalue
  rw [e] at t ⊢
  rw [t.roots_charpoly_eq_eigenvalues₀]
  apply IsGreatest.csSup_eq
  refine ⟨⟨(hs F ⟨0,h⟩ : ℂ),Multiset.mem_map.mpr ⟨⟨0,h⟩,by simp,rfl⟩,rfl⟩,?_⟩
  rintro r ⟨z,hz,rfl⟩
  obtain ⟨i,_,rfl⟩ := Multiset.mem_map.mp hz
  exact t.eigenvalues₀_antitone (show (⟨0,h⟩ : Fin (Fintype.card V)) ≤ i from Nat.zero_le _)

theorem solution : Audit.A4336.claim_16 ↔ Audit.A4336s16.claim_1 := by
  constructor
  · intro a V _ E e h
    have b := a V E
    rw [big36 (matClean e) h,rad36 (matClean e)] at b
    exact b
  · intro a V v d E
    by_cases h : 0 < Fintype.card V
    · cases Subsingleton.elim (fun x y : V => Classical.propDecidable (x = y)) d
      rw [big36 (matTrim E) h,rad36 (matTrim E)]
      exact a V (trimE E) (cleanE E) h
    · have i : IsEmpty V := Fintype.card_eq_zero_iff.mp (Nat.eq_zero_of_not_pos h)
      unfold largestEigenvalue Audit.A4336.spectralRadius
      rw [(hermAdj_hermitian E).roots_charpoly_eq_eigenvalues]
      simp

end Sub.S5530
