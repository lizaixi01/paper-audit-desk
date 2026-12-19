import Mathlib
import Audit.A1900

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8351

open Audit.A1900

-- The two heads have respectively four and three choices. The common
-- tail contributes 1 on one side and -1 between different sides.
private lemma full_norm : ∀ i, dotTriple (fullHead i) (fullHead i) = 3 := by decide

private lemma snake_norm : ∀ i, dotTriple (snakeHead i) (snakeHead i) = 2 := by decide

private lemma full_pair :
    ∀ i j, i ≠ j → safeDot (dotTriple (fullHead i) (fullHead j)) := by
  unfold safeDot
  decide

private lemma mixed_pair : ∀ i j, safeDot (dotTriple (fullHead i) (snakeHead j)) := by
  unfold safeDot
  decide

private lemma mixed_pair_rev : ∀ i j, safeDot (dotTriple (snakeHead i) (fullHead j)) := by
  unfold safeDot
  decide

private lemma snake_pair :
    ∀ i j, i ≠ j → safeDot (dotTriple (snakeHead i) (snakeHead j) + 1) := by
  unfold safeDot
  decide

private lemma snake_separate : ∀ i j, safeDot (dotTriple (snakeHead i) (snakeHead j)) := by
  unfold safeDot
  decide

private lemma same_side {m : ℕ} (u v : CobraMode m) (h : u ≠ v) :
    safeDot (dotTriple (headPart u) (headPart v) + commonTail u v) := by
  rcases u with i | ⟨i,x⟩ <;> rcases v with j | ⟨j,y⟩
  · have hn : i ≠ j := fun e => h (congrArg Sum.inl e)
    simpa only [headPart,commonTail,add_zero] using full_pair i j hn
  · simpa only [headPart,commonTail,add_zero] using mixed_pair i j
  · simpa only [headPart,commonTail,add_zero] using mixed_pair_rev i j
  · by_cases hx : x = y
    · have hn : i ≠ j := by
        intro he
        subst j
        subst y
        exact h rfl
      simpa only [headPart,commonTail,ite_eq_left hx] using snake_pair i j hn
    · simpa only [headPart,commonTail,ite_eq_right hx,add_zero] using snake_separate i j

private lemma opposite_sides {m : ℕ} (u v : CobraMode m) : safeDot (-commonTail u v) := by
  rcases u with i | ⟨i,x⟩ <;> rcases v with j | ⟨j,y⟩
  · change safeDot 0
    unfold safeDot
    decide
  · change safeDot 0
    unfold safeDot
    decide
  · change safeDot 0
    unfold safeDot
    decide
  · by_cases hx : x = y <;> norm_num [commonTail,hx,safeDot]

theorem prove_claim_1 : Audit.A1900.claim_1 := by
  intro m
  refine ⟨?_,?_,?_⟩
  · simp only [CobraVertex,CobraMode,Fintype.card_prod,Fintype.card_sum,
      Fintype.card_bool,Fintype.card_fin]
    omega
  · rintro ⟨b,u⟩
    rcases u with i | ⟨i,x⟩
    · simpa [cobraDot,headPart,commonTail] using full_norm i
    · simp [cobraDot,headPart,commonTail,snake_norm]
  rintro ⟨a,u⟩ ⟨b,v⟩ h
  by_cases hab : a = b
  · subst b
    have hn : u ≠ v := fun he => h (congrArg (Prod.mk a) he)
    simpa [cobraDot] using same_side u v hn
  · simpa [cobraDot,hab] using opposite_sides u v

end Sub.S8351
