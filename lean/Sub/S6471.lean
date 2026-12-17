import Audit.A1774

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S6471

open Audit.A1774

private lemma partitionBoxTwo_eq : partitionBoxTwo = 6 := by
  decide

private lemma bool_eq_of_ne_of_ne {a b c : Bool} (h1 : a ≠ b) (h2 : a ≠ c) : b = c := by
  cases a <;> cases b <;> cases c <;> simp_all

private lemma ramsey_seven : ramseyForTwoEdges 7 := by
  intro color
  by_cases h1 : color 0 1 2 = color 1 2 3
  · exact ⟨0, 1, 2, 3, by decide, by decide, by decide, h1⟩
  by_cases h2 : color 0 1 2 = color 1 2 4
  · exact ⟨0, 1, 2, 4, by decide, by decide, by decide, h2⟩
  by_cases h3 : color 1 2 3 = color 2 3 4
  · exact ⟨1, 2, 3, 4, by decide, by decide, by decide, h3⟩
  by_cases h4 : color 1 2 4 = color 2 4 5
  · exact ⟨1, 2, 4, 5, by decide, by decide, by decide, h4⟩
  by_cases h5 : color 2 3 4 = color 3 4 5
  · exact ⟨2, 3, 4, 5, by decide, by decide, by decide, h5⟩
  by_cases h6 : color 2 4 5 = color 4 5 6
  · exact ⟨2, 4, 5, 6, by decide, by decide, by decide, h6⟩
  refine ⟨3, 4, 5, 6, by decide, by decide, by decide, ?_⟩
  have e1 : color 1 2 3 = color 1 2 4 := bool_eq_of_ne_of_ne h1 h2
  rw [e1] at h3
  have e2 : color 2 3 4 = color 2 4 5 := bool_eq_of_ne_of_ne h3 h4
  rw [e2] at h5
  exact bool_eq_of_ne_of_ne h5 h6

private def colorSix (a b c : Fin 6) : Bool :=
  if c.val = 5 then
    (a.val == 1 && b.val == 2) || (a.val == 3 && b.val == 4)
  else
    !((b.val == 1 && c.val == 2) || (b.val == 3 && c.val == 4))

private lemma colorSix_ok :
    ∀ a b c d : Fin 6, a < b → b < c → c < d → colorSix a b c ≠ colorSix b c d := by
  decide

private lemma not_ramsey_of_lt_seven (n : Nat) (hn : n < 7) : ¬ ramseyForTwoEdges n := by
  intro h
  have hle : n ≤ 6 := Nat.le_of_lt_succ hn
  let f : Fin n → Fin 6 := Fin.castLE hle
  let ⟨a, b, c, d, hab, hbc, hcd, heq⟩ := h (fun x y z => colorSix (f x) (f y) (f z))
  exact colorSix_ok (f a) (f b) (f c) (f d) hab hbc hcd heq

theorem solution : Audit.A1774.claim_1 := by
  unfold Audit.A1774.claim_1
  rw [partitionBoxTwo_eq]
  exact ⟨ramsey_seven, not_ramsey_of_lt_seven⟩

end Sub.S6471
