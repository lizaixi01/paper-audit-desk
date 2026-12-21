import Mathlib
import Audit.A7504

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9256

open Audit.A7504

theorem w539_avoids_two (p : Equiv.Perm (Fin 2)) : Avoids p pat1342 := by
  rintro ⟨e, he, -⟩
  have h01 : e 0 < e 1 := he (by decide)
  have h12 : e 1 < e 2 := he (by decide)
  have h23 : e 2 < e 3 := he (by decide)
  have hlt := (e 3).is_lt
  omega

theorem w539_indecomp_one : Indecomposable (1 : Equiv.Perm (Fin 2)) := by
  rintro ⟨k, hk0, hk2, hk⟩
  interval_cases k
  have h := hk 0 1 (by norm_num) (by norm_num)
  simp at h

theorem w539_not_indecomp_swap :
    ¬ Indecomposable (Equiv.swap (0 : Fin 2) 1) := by
  intro h
  exact h ⟨1, by norm_num, by norm_num, by decide⟩

theorem w539_perm_fin_two (p : Equiv.Perm (Fin 2)) :
    p = 1 ∨ p = Equiv.swap 0 1 := by
  have h01 : ∀ x : Fin 2, x = 0 ∨ x = 1 := by decide
  rcases h01 (p 0) with hp0 | hp0
  · left
    apply Equiv.ext
    intro i
    fin_cases i
    · simpa using hp0
    · rcases h01 (p 1) with h | h
      · exfalso
        have hinj := p.injective (show p 1 = p 0 by rw [h, hp0])
        exact absurd hinj (by decide)
      · simpa using h
  · right
    apply Equiv.ext
    intro i
    fin_cases i
    · simpa using hp0
    · rcases h01 (p 1) with h | h
      · simpa using h
      · exfalso
        have hinj := p.injective (show p 1 = p 0 by rw [h, hp0])
        exact absurd hinj (by decide)

theorem w539_I_two : I 2 = 1 := by
  classical
  apply Fintype.card_eq_one_iff.mpr
  refine ⟨⟨1, w539_indecomp_one, w539_avoids_two 1⟩, ?_⟩
  rintro ⟨p, hp⟩
  apply Subtype.ext
  rcases w539_perm_fin_two p with rfl | rfl
  · rfl
  · exact absurd hp.1 w539_not_indecomp_swap

theorem w539_tn_two : tn 2 = 3 := by
  norm_num [tn]

theorem refute_claim_4 : ¬ Audit.A7504.claim_4 := by
  intro h
  have h2 := h 2 (by norm_num)
  rw [w539_I_two, w539_tn_two] at h2
  norm_num at h2

end Sub.S9256
