import Audit.A4336
import Audit.A4336s19

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S5534

open Audit.A4336 Audit.A4336s19 Matrix Finset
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

theorem solution : Audit.A4336.claim_19 ↔ Audit.A4336s19.claim_1 := by
  have m (n : ℕ) (h : 3 ≤ n) : hermAdj (necklaceE n) = herm (necklace n) := by
    have e : necklaceE n = necklace n := by
      unfold necklaceE
      rw [dite_eq_left (show 0 < n by omega)]
      let : NeZero (2*n) := ⟨by omega⟩
      have t : (1 : Fin (2*n)).val = 1 := by
        rw [Fin.val_one']
        exact Nat.mod_eq_of_lt (by omega)
      funext x y
      cases x <;> cases y <;> try rfl
      rename_i u v
      apply propext
      change v = u + 1 ↔ v.val = _
      rw [Fin.ext_iff, Fin.val_add,t]
    rw [e]
    apply matClean
    rintro (i|i)
    · change i.val ≠ (i.val + 1) % (2*n)
      have l := i.isLt
      by_cases r : i.val + 1 < 2*n
      · rw [Nat.mod_eq_of_lt r]
        omega
      · rw [show i.val+1 = 2*n by omega,Nat.mod_self]
        omega
    · exact fun h' => h'
  constructor
  · intro a n hn
    have h := a n hn
    rw [m n hn] at h
    exact h
  · intro a n hn
    rw [m n hn]
    exact a n hn

end Sub.S5534
