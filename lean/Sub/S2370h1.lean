import Mathlib
import Audit.A2370

set_option autoImplicit false

namespace Sub.S2370h1

theorem solution : ¬ Audit.A2370.claim_1 := by
  intro h
  letI : DecidableRel (⊥ : SimpleGraph (Fin 1)).Adj := fun _ _ => isFalse id
  have htree : (⊥ : SimpleGraph (Fin 1)).IsTree := by
    refine ⟨?_, ?_⟩
    · refine ⟨?_⟩
      intro u v
      have huv : u = v := Subsingleton.elim u v
      subst huv
      exact ⟨SimpleGraph.Walk.nil⟩
    · intro v p hp
      cases p with
      | nil =>
          first
            | simp at hp
            | simp [SimpleGraph.Walk.IsCycle] at hp
            | exact absurd hp (by simp [SimpleGraph.Walk.IsCycle])
            | exact absurd hp (by decide)
            | (have hlen := hp.2; simp at hlen; exact False.elim hlen)
            | (have hlen := hp.length_pos; simp at hlen; exact False.elim hlen)
      | cons hadj ptail => exact False.elim hadj
  have heq : Audit.A2370.attachedAdj (p := 2 + 0) (⊥ : SimpleGraph (Fin 1)) (0 : Fin 1) false = Audit.A2370.attachedAdj (p := 2 + 0) (⊥ : SimpleGraph (Fin 1)) (0 : Fin 1) true := by
    funext i j
    fin_cases i <;> fin_cases j <;> rfl
  have hlt := h 1 0 (⊥ : SimpleGraph (Fin 1)) (0 : Fin 1) 0 htree (le_refl 0) (by norm_num)
  rw [heq] at hlt
  exact (lt_irrefl _ hlt)

end Sub.S2370h1
