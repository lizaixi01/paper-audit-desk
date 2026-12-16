import Audit.A4336
import Audit.A4336s15

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S5528

open Audit.A4336 Audit.A4336s15 Matrix Finset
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

theorem solution : Audit.A4336.claim_15 ↔ Audit.A4336s15.claim_1 := by
  constructor
  · intro a V W _ _ E F h k
    have r := a V W E F
    have t : ∀ x, ¬ cartProd E F x x := by
      intro x
      simp [cartProd,h,k]
    rw [matClean t,matClean h,matClean k] at r
    exact r
  · intro a V W _ _ d e' E F
    cases Subsingleton.elim (fun x y : V => Classical.propDecidable (x = y)) d
    cases Subsingleton.elim (fun x y : W => Classical.propDecidable (x = y)) e'
    have e : trimE (cartProd E F) = cartE (trimE E) (trimE F) := by
      funext x y
      obtain ⟨u,s⟩ := x
      obtain ⟨v,t⟩ := y
      apply propext
      simp only [trimE,cartE,cartProd,Ne,Prod.mk.injEq]
      tauto
    rw [matTrim,matTrim,matTrim,e]
    exact a V W (trimE E) (trimE F) (cleanE E) (cleanE F)

end Sub.S5528
