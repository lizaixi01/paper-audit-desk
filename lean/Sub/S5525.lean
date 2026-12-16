import Audit.A4336
import Audit.A4336s2

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S5525

open Audit.A4336 Audit.A4336s2 Matrix Finset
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

theorem solution : Audit.A4336.claim_2 ↔ Audit.A4336s2.claim_1 := by
  constructor
  · intro a V _ _ E h u
    have t := a V E u
    rw [matClean h] at t
    have s : (univ.filter fun v => underAdj E u v) = (univ.filter fun v => E u v ∨ E v u) := by
      apply Finset.filter_congr
      intro v _
      by_cases e : u = v
      · subst v
        simp [underAdj,h]
      · simp [underAdj,e]
    rw [s] at t
    exact t
  · intro a V _ _ E u
    have t := a V (trimE E) (cleanE E) u
    rw [matTrim]
    have s : (univ.filter fun v => trimE E u v ∨ trimE E v u) =
        (univ.filter fun v => underAdj E u v) := by
      apply Finset.filter_congr
      intro v _
      by_cases e : u = v
      · subst v
        simp [underAdj,trimE]
      · simp [underAdj,trimE,e,Ne.symm e]
    rw [s] at t
    exact t

end Sub.S5525
