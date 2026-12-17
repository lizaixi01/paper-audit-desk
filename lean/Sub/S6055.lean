import Audit.A1732
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S6055

open Audit.A1732

-- This is the cited strict bound in the paragraph before Theorem 3.1,
-- not Theorem 3.1 itself. The latter explicitly gives equality at alpha = 1.
theorem refute_claim_1 : ¬ claim_1 := by
  intro h
  let g := SimpleGraph.starGraph (0 : Fin 3)
  have h0 : g.degree 0 = 2 := by simp [g, SimpleGraph.degree_starGraph_center]
  have hd (u : Fin 3) : g.degree u ≤ 2 := by
    by_cases hu : u = 0
    · subst u
      exact h0.le
    · change (SimpleGraph.starGraph (0 : Fin 3)).degree u ≤ 2
      rw [SimpleGraph.degree_starGraph_of_ne_center hu]
      decide
  have ht : alphaTop g 1 2 := by
    constructor
    · let x : Fin 3 → ℝ := fun u => if u = 0 then 1 else 0
      refine ⟨x, ?_, ?_⟩
      · intro he
        have hzero := congrFun he 0
        norm_num [x] at hzero
      · intro u
        by_cases hu : u = 0
        · subst u
          simp [x, h0]
        · simp [x, hu]
    · intro mu hmu
      obtain ⟨x, hx, he⟩ := hmu
      have hex : ∃ u, x u ≠ 0 := by
        by_contra hn
        apply hx
        funext u
        by_contra hu
        exact hn ⟨u, hu⟩
      obtain ⟨u, hu⟩ := hex
      have hu' : mu * x u = (g.degree u : ℝ) * x u := by simpa using he u
      rw [mul_left_inj' hu] at hu'
      rw [hu']
      exact_mod_cast hd u
  have hbad := h 3 g 2 1 2 (SimpleGraph.isTree_starGraph 0) hd ⟨0, h0⟩
    (by decide) (by norm_num) (by norm_num) ht
  norm_num at hbad

theorem prove_claim_2 : claim_2 := by
  intro a b c t ha hb
  dsimp
  have hp : 0 < a + b := add_pos ha hb
  have hne : a + b ≠ 0 := hp.ne'
  have he : a*t^2 + b*(t-c)^2 - a*b*c^2/(a+b) =
      (a+b)*(t-b*c/(a+b))^2 := by
    field_simp
    ring
  refine ⟨sub_nonneg.mp (he.symm ▸ mul_nonneg hp.le (sq_nonneg _)), ?_⟩
  constructor
  · intro ht
    have hz : (a+b)*(t-b*c/(a+b))^2 = 0 := by rw [← he, ht, sub_self]
    have hs := (mul_eq_zero.mp hz).resolve_left hne
    nlinarith
  · intro ht
    apply sub_eq_zero.mp
    rw [he, ht, sub_self]
    ring

end Sub.S6055
