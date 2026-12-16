import Audit.A4336
import Audit.A4336s18

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S5532

open Audit.A4336 Audit.A4336s18 Matrix Finset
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

theorem solution : Audit.A4336.claim_18 ↔ Audit.A4336s18.claim_1 := by
  constructor
  · intro a V _ E h
    have t : ∀ u v, ¬ isDigon E u v := fun u v d => h u v d.2.1 d.2.2
    have b := a V E t
    unfold symmetricSpectrum at b
    rw [matClean (show ∀ x, ¬ E x x from fun x h' => h x x h' h')] at b
    exact b.symm
  · intro a V _ d E h
    cases Subsingleton.elim (fun x y : V => Classical.propDecidable (x = y)) d
    have b : oriented (trimE E) :=
      fun u v p q => h u v ⟨p.1,p.2,q.2⟩
    unfold symmetricSpectrum
    rw [matTrim]
    exact (a V (trimE E) b).symm

end Sub.S5532
